import dataclasses
import errno
import fcntl
import os
from pathlib import Path
import resource
import signal
import socket
import subprocess
import sys
import tempfile
import time
import unittest


HELPER_EXIT = 23
EOF_EXIT = 70
CONTROL_BUFFER_SIZE = 4096
LOW_NOFILE_LIMIT = 256


def _runfile(*candidates: str) -> Path:
    runfiles = os.environ.get("RUNFILES_DIR") or os.environ.get("TEST_SRCDIR")
    workspace = os.environ.get("TEST_WORKSPACE", "_main")
    if runfiles:
        root = Path(runfiles) / workspace
        for relative in candidates:
            candidate = root / relative
            if candidate.is_file():
                return candidate
    raise RuntimeError(f"could not locate test data; tried {candidates!r}")


def _lean_guard() -> Path:
    return _runfile("lean/process_guard", "process_guard")


def _reference_guard() -> Path:
    return _runfile(
        "lean/Test/reference_process_guard",
        "lean/Test/reference/process_guard",
    )


def _receive_line(control: socket.socket) -> bytes:
    response = bytearray()
    while not response.endswith(b"\n"):
        # Read exactly one response frame. A guard may enqueue the response to
        # a completed prefix immediately before a fatal framing response.
        chunk = control.recv(1)
        if not chunk:
            raise RuntimeError("process guard closed its control socket")
        response.extend(chunk)
        if len(response) > 128:
            raise RuntimeError(f"oversized process guard response: {response!r}")
    return bytes(response)


def _record_fatal_response(
    control: socket.socket,
    directory: Path,
    response: bytes,
) -> None:
    with (directory / "response").open("wb") as output:
        output.write(response)
        output.flush()
        os.fsync(output.fileno())
    try:
        trailing = control.recv(1)
    except ConnectionResetError:
        return
    if trailing:
        raise RuntimeError(f"unexpected response after fatal frame: {trailing!r}")


def _edge_helper(
    mode: str,
    directory: Path,
    expected_protocol: str,
    control: socket.socket,
) -> int:
    if os.environ.get("PROCESS_GUARD_PROTOCOL") != expected_protocol:
        return 91
    control.settimeout(20)
    (directory / "daemon-started").write_text("yes\n")

    if mode == "nul":
        # The Lean guard retires immediately after writing ERROR. Ignore TERM
        # long enough to durably record that response before KILL escalation.
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        control.sendall(b"PING\x00junk\n")
        response = _receive_line(control)
        with (directory / "response").open("wb") as output:
            output.write(response)
            output.flush()
            os.fsync(output.fileno())
        if response.startswith(b"ERROR "):
            # Give the fail-closed guard time to make protocol failure, rather
            # than the helper's own exit, the observed stop reason.
            time.sleep(1)
        return HELPER_EXIT

    if mode == "completed-prefix-nul-split":
        # Include the completed PING and the fatal byte in the first write.
        # Waiting for the prefix response before sending the frame suffix
        # makes the split delivery deterministic rather than scheduler timing.
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        control.sendall(b"PING\nPING\x00")
        first = _receive_line(control)
        try:
            control.sendall(b"junk\n")
        except (BrokenPipeError, ConnectionResetError):
            # Lean is allowed to close after its fatal framing response.
            pass
        second = _receive_line(control)
        with (directory / "response").open("wb") as output:
            output.write(first + second)
            output.flush()
            os.fsync(output.fileno())
        if second.startswith(b"ERROR "):
            time.sleep(1)
        return HELPER_EXIT

    if mode == "invalid-utf8":
        control.sendall(b"PING\xff\n")
        first = _receive_line(control)
        control.sendall(b"PING\n")
        second = _receive_line(control)
        (directory / "response").write_bytes(first + second)
        return HELPER_EXIT

    if mode == "maximum-frame":
        # The fixed buffer includes the newline, so a 4095-byte payload is a
        # complete (though syntactically invalid) frame. Its EINVAL response
        # must not poison the following PING.
        control.sendall(b"A" * (CONTROL_BUFFER_SIZE - 1) + b"\n")
        first = _receive_line(control)
        control.sendall(b"PING\n")
        second = _receive_line(control)
        (directory / "response").write_bytes(first + second)
        return HELPER_EXIT

    if mode == "oversized-frame":
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        control.sendall(b"A" * CONTROL_BUFFER_SIZE)
        response = _receive_line(control)
        _record_fatal_response(control, directory, response)
        return HELPER_EXIT

    if mode == "completed-prefix-oversized-tail":
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        control.sendall(b"PING\n" + b"A" * CONTROL_BUFFER_SIZE)
        first = _receive_line(control)
        second = _receive_line(control)
        _record_fatal_response(control, directory, first + second)
        return HELPER_EXIT

    if mode == "credential-cleanup-failure":
        retained = directory / "credentials" / "retained-directory"
        retained.mkdir()
        (retained / "entry").write_bytes(b"must remain for outer cleanup\n")
        return HELPER_EXIT

    return 92


@dataclasses.dataclass(frozen=True)
class GuardOutcome:
    returncode: int
    response: bytes
    daemon_started: bool
    credentials: tuple[str, ...]
    lifetime_lock_free: bool


def _lock_is_free(path: Path) -> bool:
    descriptor = os.open(path, os.O_RDWR | os.O_CREAT, 0o600)
    try:
        try:
            fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return True
        except BlockingIOError:
            return False
    finally:
        os.close(descriptor)


def _run_guard(
    guard: Path,
    directory: Path,
    *,
    expected_protocol: str,
    helper_mode: str | None = None,
    credential_mode: int = 0o700,
    linked_bootstrap: bool = False,
    missing_command: bool = False,
    nofile_limit: tuple[int, int] | None = None,
) -> GuardOutcome:
    credentials = directory / "credentials"
    credentials.mkdir(mode=credential_mode)
    credentials.chmod(credential_mode)
    leases = directory / "operation-leases"
    leases.mkdir(mode=0o700)
    lifetime_lock = directory / "lifetime.lock"

    if linked_bootstrap:
        bootstrap = (directory / "bootstrap.source").open("w+b")
        os.fchmod(bootstrap.fileno(), 0o600)
    else:
        bootstrap = tempfile.TemporaryFile(mode="w+b")
    with bootstrap:
        bootstrap.write(b"example.token=edge-test-secret\n")
        bootstrap.flush()
        os.fsync(bootstrap.fileno())
        bootstrap.seek(0)

        if missing_command:
            command = [str(directory / "definitely-missing-command")]
        else:
            if helper_mode is None:
                raise ValueError("helper_mode is required unless missing_command is true")
            command = [
                sys.executable,
                str(Path(__file__).resolve()),
                "--edge-helper",
                helper_mode,
                str(directory),
                expected_protocol,
            ]

        process = subprocess.Popen(
            [
                str(guard),
                "--control-fd",
                "3",
                "--bootstrap-fd",
                "0",
                "--control-request-timeout-ms",
                "5000",
                "--startup-heartbeat-timeout-ms",
                "20000",
                "--heartbeat-timeout-ms",
                "20000",
                "--term-timeout-ms",
                "3000",
                "--kill-timeout-ms",
                "5000",
                "--lifetime-lock",
                str(lifetime_lock),
                "--retire-request",
                str(directory / "retire.request"),
                "--operation-leases",
                str(leases),
                "--credential-directory",
                str(credentials),
                "--",
                *command,
            ],
            stdin=bootstrap,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            preexec_fn=(
                None
                if nofile_limit is None
                else lambda: resource.setrlimit(resource.RLIMIT_NOFILE, nofile_limit)
            ),
        )
        try:
            stdout, stderr = process.communicate(timeout=30)
        except subprocess.TimeoutExpired as error:
            process.kill()
            stdout, stderr = process.communicate(timeout=2)
            raise AssertionError(
                f"guard timed out; stdout={stdout!r}; stderr={stderr!r}"
            ) from error
    if stdout:
        raise AssertionError(f"unexpected guard stdout: {stdout!r}")
    # Diagnostics differ only in executable spelling and are deliberately not
    # part of resource-state comparison. Keep stderr in timeout diagnostics.
    if process.returncode is None:
        raise AssertionError(f"guard did not exit; stderr={stderr!r}")
    response_path = directory / "response"
    return GuardOutcome(
        returncode=process.returncode,
        response=response_path.read_bytes() if response_path.exists() else b"",
        daemon_started=(directory / "daemon-started").exists(),
        credentials=tuple(sorted(path.name for path in credentials.iterdir())),
        lifetime_lock_free=_lock_is_free(lifetime_lock),
    )


class DifferentialEdgeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lean = _lean_guard()
        cls.reference = _reference_guard()

    def test_help_preserves_supplied_argv_zero(self) -> None:
        for guard in (self.reference, self.lean):
            completed = subprocess.run(
                ["custom-process-guard", "--help"],
                executable=str(guard),
                check=False,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                timeout=5,
            )
            self.assertEqual(0, completed.returncode, completed.stderr)
            self.assertEqual("", completed.stderr)
            self.assertTrue(
                completed.stdout.startswith("usage: custom-process-guard "),
                completed.stdout,
            )

    def test_non_utf8_argv_zero_records_lean_string_normalization(self) -> None:
        outcomes = []
        for guard in (self.reference, self.lean):
            outcomes.append(
                subprocess.run(
                    [b"\xff", b"--help"],
                    executable=os.fsencode(guard),
                    check=False,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    timeout=5,
                )
            )
        for completed in outcomes:
            self.assertEqual(0, completed.returncode, completed.stderr)
            self.assertEqual(b"", completed.stderr)
        self.assertTrue(outcomes[0].stdout.startswith(b"usage: \xff "))
        # Lean Strings are valid Unicode; decoding native argv replaces the
        # malformed byte instead of preserving C's byte-oriented spelling.
        self.assertTrue(outcomes[1].stdout.startswith(b"usage: \xef\xbf\xbd "))

    def test_invalid_utf8_is_rejected_without_poisoning_the_stream(self) -> None:
        outcomes = []
        for guard, expected_protocol in ((self.reference, "1"), (self.lean, "2")):
            with tempfile.TemporaryDirectory(prefix="guard-invalid-byte-") as raw:
                outcomes.append(
                    _run_guard(
                        guard,
                        Path(raw),
                        expected_protocol=expected_protocol,
                        helper_mode="invalid-utf8",
                    )
                )
        self.assertEqual(outcomes[0], outcomes[1])
        self.assertEqual(HELPER_EXIT, outcomes[0].returncode)
        self.assertEqual(f"ERROR {errno.EINVAL}\nOK\n".encode(), outcomes[0].response)

    def test_maximum_frame_is_accepted_without_poisoning_the_stream(self) -> None:
        outcomes = []
        for guard, expected_protocol in ((self.reference, "1"), (self.lean, "2")):
            with tempfile.TemporaryDirectory(prefix="guard-maximum-frame-") as raw:
                outcomes.append(
                    _run_guard(
                        guard,
                        Path(raw),
                        expected_protocol=expected_protocol,
                        helper_mode="maximum-frame",
                    )
                )

        self.assertEqual(outcomes[0], outcomes[1])
        self.assertEqual(HELPER_EXIT, outcomes[0].returncode)
        self.assertEqual(f"ERROR {errno.EINVAL}\nOK\n".encode(), outcomes[0].response)
        self.assertTrue(outcomes[0].daemon_started)
        self.assertEqual((), outcomes[0].credentials)
        self.assertTrue(outcomes[0].lifetime_lock_free)

    def test_oversized_frame_retires_and_releases_generation_resources(self) -> None:
        outcomes = []
        for guard, expected_protocol in ((self.reference, "1"), (self.lean, "2")):
            with tempfile.TemporaryDirectory(prefix="guard-oversized-frame-") as raw:
                outcomes.append(
                    _run_guard(
                        guard,
                        Path(raw),
                        expected_protocol=expected_protocol,
                        helper_mode="oversized-frame",
                    )
                )

        self.assertEqual(outcomes[0], outcomes[1])
        self.assertEqual(EOF_EXIT, outcomes[0].returncode)
        self.assertEqual(
            f"ERROR {errno.EMSGSIZE}\n".encode(),
            outcomes[0].response,
        )
        self.assertTrue(outcomes[0].daemon_started)
        self.assertEqual((), outcomes[0].credentials)
        self.assertTrue(outcomes[0].lifetime_lock_free)

    def test_completed_ping_precedes_oversized_tail_retirement(self) -> None:
        outcomes = []
        for guard, expected_protocol in ((self.reference, "1"), (self.lean, "2")):
            with tempfile.TemporaryDirectory(prefix="guard-prefix-oversized-") as raw:
                outcomes.append(
                    _run_guard(
                        guard,
                        Path(raw),
                        expected_protocol=expected_protocol,
                        helper_mode="completed-prefix-oversized-tail",
                    )
                )

        self.assertEqual(outcomes[0], outcomes[1])
        self.assertEqual(EOF_EXIT, outcomes[0].returncode)
        self.assertEqual(
            f"OK\nERROR {errno.EMSGSIZE}\n".encode(),
            outcomes[0].response,
        )
        self.assertTrue(outcomes[0].daemon_started)
        self.assertEqual((), outcomes[0].credentials)
        self.assertTrue(outcomes[0].lifetime_lock_free)

    def test_embedded_nul_is_an_intentional_fail_closed_hardening(self) -> None:
        with tempfile.TemporaryDirectory(prefix="guard-nul-reference-") as raw:
            reference = _run_guard(
                self.reference,
                Path(raw),
                expected_protocol="1",
                helper_mode="nul",
            )
        with tempfile.TemporaryDirectory(prefix="guard-nul-lean-") as raw:
            lean = _run_guard(
                self.lean,
                Path(raw),
                expected_protocol="2",
                helper_mode="nul",
            )

        # The C oracle parser truncates at NUL. The Lean runtime rejects the
        # byte at the framing boundary and retires the generation.
        self.assertEqual(HELPER_EXIT, reference.returncode)
        self.assertEqual(b"OK\n", reference.response)
        self.assertEqual(EOF_EXIT, lean.returncode)
        self.assertEqual(f"ERROR {errno.EINVAL}\n".encode(), lean.response)
        self.assertTrue(lean.lifetime_lock_free)
        self.assertEqual((), lean.credentials)

    def test_completed_prefix_precedes_split_nul_hardening(self) -> None:
        with tempfile.TemporaryDirectory(prefix="guard-prefix-nul-reference-") as raw:
            reference = _run_guard(
                self.reference,
                Path(raw),
                expected_protocol="1",
                helper_mode="completed-prefix-nul-split",
            )
        with tempfile.TemporaryDirectory(prefix="guard-prefix-nul-lean-") as raw:
            lean = _run_guard(
                self.lean,
                Path(raw),
                expected_protocol="2",
                helper_mode="completed-prefix-nul-split",
            )

        # The completed prefix is acknowledged first by both implementations.
        # C then truncates the split second frame at NUL, while Lean emits its
        # fatal framing response before retiring and cleaning the generation.
        self.assertEqual(HELPER_EXIT, reference.returncode)
        self.assertEqual(b"OK\nOK\n", reference.response)
        self.assertEqual(EOF_EXIT, lean.returncode)
        self.assertEqual(f"OK\nERROR {errno.EINVAL}\n".encode(), lean.response)
        self.assertTrue(lean.lifetime_lock_free)
        self.assertEqual((), lean.credentials)

    def test_post_start_credential_cleanup_failure_matches_reference(self) -> None:
        outcomes = []
        for guard, expected_protocol in ((self.reference, "1"), (self.lean, "2")):
            with tempfile.TemporaryDirectory(prefix="guard-cleanup-failure-") as raw:
                outcomes.append(
                    _run_guard(
                        guard,
                        Path(raw),
                        expected_protocol=expected_protocol,
                        helper_mode="credential-cleanup-failure",
                    )
                )

        self.assertEqual(outcomes[0], outcomes[1])
        self.assertEqual(HELPER_EXIT, outcomes[0].returncode)
        self.assertTrue(outcomes[0].daemon_started)
        self.assertEqual(("retained-directory",), outcomes[0].credentials)
        self.assertTrue(outcomes[0].lifetime_lock_free)

    def test_resource_failures_match_reference_cleanup(self) -> None:
        scenarios = (
            {"credential_mode": 0o755, "helper_mode": "invalid-utf8"},
            {"linked_bootstrap": True, "helper_mode": "invalid-utf8"},
            {"missing_command": True},
        )
        for scenario in scenarios:
            with self.subTest(scenario=scenario):
                outcomes = []
                for guard, expected_protocol in (
                    (self.reference, "1"),
                    (self.lean, "2"),
                ):
                    with tempfile.TemporaryDirectory(prefix="guard-resource-") as raw:
                        outcomes.append(
                            _run_guard(
                                guard,
                                Path(raw),
                                expected_protocol=expected_protocol,
                                **scenario,
                            )
                        )
                self.assertEqual(outcomes[0], outcomes[1])
                self.assertEqual(EOF_EXIT, outcomes[0].returncode)
                self.assertFalse(outcomes[0].daemon_started)
                self.assertEqual((), outcomes[0].credentials)
                self.assertTrue(outcomes[0].lifetime_lock_free)

    def test_low_hard_nofile_limit_is_intentional_preflight_hardening(self) -> None:
        nofile_limit = (LOW_NOFILE_LIMIT, LOW_NOFILE_LIMIT)
        with tempfile.TemporaryDirectory(prefix="guard-nofile-reference-") as raw:
            reference = _run_guard(
                self.reference,
                Path(raw),
                expected_protocol="1",
                helper_mode="invalid-utf8",
                nofile_limit=nofile_limit,
            )
        with tempfile.TemporaryDirectory(prefix="guard-nofile-lean-") as raw:
            lean = _run_guard(
                self.lean,
                Path(raw),
                expected_protocol="2",
                helper_mode="invalid-utf8",
                nofile_limit=nofile_limit,
            )

        # The C reference starts with a low descriptor ceiling. Production
        # Lean intentionally fails closed before generation effects because it
        # cannot reserve capacity for pidfd-backed supervisor state.
        self.assertEqual(HELPER_EXIT, reference.returncode)
        self.assertEqual(f"ERROR {errno.EINVAL}\nOK\n".encode(), reference.response)
        self.assertTrue(reference.daemon_started)
        self.assertEqual((), reference.credentials)
        self.assertTrue(reference.lifetime_lock_free)

        self.assertEqual(EOF_EXIT, lean.returncode)
        self.assertEqual(b"", lean.response)
        self.assertFalse(lean.daemon_started)
        self.assertEqual((), lean.credentials)
        self.assertTrue(lean.lifetime_lock_free)


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "--edge-helper":
        # Let process exit close the control socket for normal daemon exits.
        control = socket.socket(fileno=int(os.environ["PROCESS_GUARD_FD"]))
        os._exit(_edge_helper(sys.argv[2], Path(sys.argv[3]), sys.argv[4], control))
    unittest.main()
