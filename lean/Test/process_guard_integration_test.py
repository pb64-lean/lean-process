"""Process-guard launch, protocol, containment, and resource-lifetime tests."""

import errno
import fcntl
import os
from pathlib import Path
import resource
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time
import unittest


CONTROL_FD_ENV = "PROCESS_GUARD_FD"
PROTOCOL_ENV = "PROCESS_GUARD_PROTOCOL"
HELPER_EXIT = 23
EOF_EXIT = 70
RENEWAL_LEASE_MS = 1_000


def _request(control: socket.socket, message: str) -> str:
    control.sendall(message.encode("ascii") + b"\n")
    response = bytearray()
    while not response.endswith(b"\n"):
        chunk = control.recv(64)
        if not chunk:
            raise RuntimeError("process guard closed its control socket")
        response.extend(chunk)
        if len(response) > 128:
            raise RuntimeError(f"oversized process guard response: {response!r}")
    return response.decode("ascii").strip()


def _spawn_victim(
    pid_file: Path,
    *,
    ignore_term: bool = True,
    start_new_session: bool = True,
) -> subprocess.Popen:
    source = """
import os
from pathlib import Path
import signal
import sys
import time

if sys.argv[2] == "ignore":
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
Path(sys.argv[1]).write_text(str(os.getpid()))
while True:
    time.sleep(1)
"""
    process = subprocess.Popen(
        [
            sys.executable,
            "-c",
            source,
            str(pid_file),
            "ignore" if ignore_term else "default",
        ],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        close_fds=True,
        start_new_session=start_new_session,
    )
    deadline = time.monotonic() + 5
    while time.monotonic() < deadline:
        if pid_file.exists():
            return process
        if process.poll() is not None:
            raise RuntimeError(f"victim exited before publishing its pid: {process.returncode}")
        time.sleep(0.01)
    process.kill()
    raise RuntimeError("victim did not publish its pid")


def _prepare_registration(control: socket.socket, process_group: int) -> str:
    response = _request(control, f"REGISTER {process_group}")
    words = response.split()
    if len(words) != 3 or words[:2] != ["OK", "REGISTERED"]:
        raise RuntimeError(f"REGISTER failed: {response}")
    token = words[2]
    if not token.isascii() or not token.isdecimal() or int(token) <= 0:
        raise RuntimeError(f"REGISTER returned an invalid token: {response}")
    return token


def _confirm_registration(
    control: socket.socket,
    process_group: int,
    token: str,
) -> None:
    # The v2 contract requires caller-owned identity revalidation between the
    # tentative pidfd bind and confirmation.  Every test victim is gated/alive
    # here, so numeric PID reuse is impossible across this observation.
    if os.getpgid(process_group) != process_group:
        raise RuntimeError("registered process ceased to be its group leader")
    response = _request(control, f"CONFIRM {token}")
    if response != "OK":
        raise RuntimeError(f"CONFIRM failed: {response}")


def _register(control: socket.socket, process_group: int) -> str:
    token = _prepare_registration(control, process_group)
    _confirm_registration(control, process_group, token)
    return token


def _configure_guard_process(
    nofile_limit: tuple[int, int] | None,
    ignore_sigchld: bool,
) -> None:
    if nofile_limit is not None:
        resource.setrlimit(resource.RLIMIT_NOFILE, nofile_limit)
    if ignore_sigchld:
        signal.signal(signal.SIGCHLD, signal.SIG_IGN)


def _helper(arguments: list[str], control: socket.socket) -> int:
    mode = arguments[0]
    directory = Path(arguments[1])
    if os.environ.get(PROTOCOL_ENV) != "2":
        return 91
    control.settimeout(5)

    if mode == "exit-with-registered-group":
        victim = _spawn_victim(directory / "victim.pid")
        try:
            token = _register(control, victim.pid)
        except RuntimeError:
            return 92
        (directory / "registered").write_text(token)
        os._exit(HELPER_EXIT)

    if mode == "exit-with-same-group-child":
        (directory / "daemon.pid").write_text(str(os.getpid()))
        _spawn_victim(
            directory / "same-group-child.pid",
            start_new_session=False,
        )
        os._exit(HELPER_EXIT)

    if mode == "close-control":
        (directory / "daemon.pid").write_text(str(os.getpid()))
        control.close()
        while True:
            time.sleep(1)

    if mode == "close-control-with-credentials":
        victim = _spawn_victim(directory / "victim.pid")
        try:
            _register(control, victim.pid)
        except RuntimeError:
            return 114
        credentials = directory / "credentials"
        (credentials / "bootstrap").write_text("bootstrap-secret")
        (credentials / "secret.json").write_text("operation-secret")
        outside = directory / "outside-credential-target"
        outside.write_text("unchanged")
        (credentials / "outside-link").symlink_to(outside)
        (directory / "credentials-ready").write_text("yes")
        control.close()
        while True:
            time.sleep(1)

    if mode == "close-control-with-invalid-credential-entry":
        (directory / "credentials" / "unexpected-directory").mkdir()
        (directory / "credentials-ready").write_text("yes")
        control.close()
        while True:
            time.sleep(1)

    if mode == "close-control-with-active-lease":
        (directory / "daemon.pid").write_text(str(os.getpid()))
        (directory / "operation-leases" / "active").touch(mode=0o600)
        (directory / "retire.request").touch(mode=0o600)
        (directory / "retire-pending").write_text("yes")
        control.close()
        while True:
            time.sleep(1)

    if mode == "exit-with-active-lease":
        victim = _spawn_victim(directory / "victim.pid")
        try:
            _register(control, victim.pid)
        except RuntimeError:
            return 113
        (directory / "operation-leases" / "active").touch(mode=0o600)
        (directory / "retire.request").touch(mode=0o600)
        (directory / "retire-pending").write_text("yes")
        os._exit(HELPER_EXIT)

    if mode == "register-and-wait":
        (directory / "daemon.pid").write_text(str(os.getpid()))
        victim = _spawn_victim(directory / "victim.pid")
        try:
            token = _register(control, victim.pid)
        except RuntimeError:
            return 93
        (directory / "registered").write_text(token)
        while True:
            time.sleep(1)

    if mode == "ping-once-and-wait":
        (directory / "daemon.pid").write_text(str(os.getpid()))
        victim = _spawn_victim(directory / "victim.pid")
        try:
            _register(control, victim.pid)
        except RuntimeError:
            return 110
        if _request(control, "PING") != "OK":
            return 111
        (directory / "heartbeat-started").write_text("yes")
        while True:
            time.sleep(1)

    if mode == "ping-until-exit":
        if _request(control, "PING") != "OK":
            return 112
        # Sustain renewals for four lease periods after the initial heartbeat.
        deadline = time.monotonic() + 4 * RENEWAL_LEASE_MS / 1_000
        pings = 1
        while time.monotonic() < deadline:
            time.sleep(0.02)
            if _request(control, "PING") != "OK":
                return 112
            pings += 1
        (directory / "heartbeat-count").write_text(str(pings))
        return HELPER_EXIT

    if mode == "ping-and-exit":
        if _request(control, "PING") != "OK":
            return 115
        return 0

    if mode == "record-environment":
        (directory / "inherited-environment").write_text(
            os.environ.get("PROCESS_TEST_SENTINEL", "missing"),
        )
        return 0

    if mode == "record-nix-environment":
        names = ("NIX_BUILD_TOP", "TEMP", "TMP", "TMPDIR")
        (directory / "inherited-nix-environment").write_text(
            "".join(f"{name}={os.environ.get(name, '<absent>')}\n" for name in names),
        )
        return 0

    if mode == "record-nofile":
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        (directory / "nofile-limit").write_text(f"{soft} {hard}\n")
        return 0

    if mode == "tentative-control-loss":
        victim = _spawn_victim(directory / "victim.pid")
        try:
            token = _prepare_registration(control, victim.pid)
        except RuntimeError:
            return 116
        (directory / "tentative").write_text(token)
        control.close()
        while True:
            time.sleep(1)

    if mode == "registered-leader-exit-descendant":
        source = """
import os
from pathlib import Path
import signal
import sys
import time

directory = Path(sys.argv[1])
child = os.fork()
if child == 0:
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    (directory / "descendant.pid").write_text(str(os.getpid()))
    while True:
        time.sleep(1)
(directory / "leader.pid").write_text(str(os.getpid()))
while not (directory / "exit-leader").exists():
    time.sleep(0.01)
"""
        leader = subprocess.Popen(
            [sys.executable, "-c", source, str(directory)],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            close_fds=True,
            start_new_session=True,
        )
        leader_pid = _read_pid(directory / "leader.pid")
        _read_pid(directory / "descendant.pid")
        try:
            _register(control, leader_pid)
        except RuntimeError:
            leader.kill()
            leader.wait()
            return 117
        (directory / "exit-leader").write_text("yes\n")
        if leader.wait(timeout=5) != 0:
            return 118
        (directory / "leader-reaped").write_text("yes\n")
        return HELPER_EXIT

    if mode == "register-nonleader":
        child = os.fork()
        if child == 0:
            while True:
                time.sleep(1)
        try:
            response = _request(control, f"REGISTER {child}")
            (directory / "response").write_text(response)
        finally:
            os.kill(child, signal.SIGKILL)
            os.waitpid(child, 0)
        return 0

    if mode == "unregister":
        victim = _spawn_victim(directory / "victim.pid")
        try:
            token = _prepare_registration(control, victim.pid)
        except RuntimeError:
            return 94
        if _request(control, f"ABORT {token}") != "OK":
            return 95
        (directory / "unregistered").write_text("yes")
        return 0

    if mode == "invalid-registration":
        own_group = os.getpgrp()
        response = _request(control, f"REGISTER {own_group}")
        (directory / "response").write_text(response)
        return 0

    if mode == "count-once":
        with (directory / "starts").open("a") as stream:
            stream.write("started\n")
        return 17

    if mode == "child-host-gate":
        ready = directory / "host.ready"
        marker = directory / "host-command-ran"
        host = subprocess.Popen(
            [
                str(_runfiles_guard()),
                "child-host",
                "--ready-file",
                str(ready),
                "--startup-timeout-ms",
                "5000",
                "--",
                sys.executable,
                str(Path(__file__).resolve()),
                "--host-payload",
                str(marker),
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            close_fds=True,
        )
        published_pid = _read_host_ready(ready)
        if published_pid != host.pid or marker.exists():
            host.kill()
            host.wait()
            return 97
        try:
            token = _register(control, host.pid)
        except RuntimeError:
            host.kill()
            host.wait()
            return 98
        (directory / "registered-before-release").write_text("yes")
        assert host.stdin is not None
        host.stdin.write(b"\x01")
        host.stdin.flush()
        host.stdin.close()
        if host.wait(timeout=5) != 0:
            return 99
        if _request(control, f"RELEASE {token}") != "OK 0":
            return 101
        return 0

    if mode == "child-host-eof":
        ready = directory / "host-eof.ready"
        marker = directory / "host-eof-command-ran"
        host = subprocess.Popen(
            [
                str(_runfiles_guard()),
                "child-host",
                "--ready-file",
                str(ready),
                "--startup-timeout-ms",
                "5000",
                "--",
                sys.executable,
                str(Path(__file__).resolve()),
                "--host-payload",
                str(marker),
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            close_fds=True,
        )
        if _read_host_ready(ready) != host.pid:
            host.kill()
            host.wait()
            return 102
        assert host.stdin is not None
        host.stdin.close()
        status = host.wait(timeout=5)
        (directory / "host-eof-status").write_text(str(status))
        return 0 if not marker.exists() else 103

    if mode == "signal-escalation":
        victim = _spawn_victim(directory / "victim.pid")
        try:
            token = _register(control, victim.pid)
        except RuntimeError:
            return 104
        if _request(control, f"SIGNAL {token} TERM") != "OK":
            return 105
        time.sleep(0.1)
        if victim.poll() is not None or _request(control, f"RELEASE {token}") != "OK 1":
            return 106
        if _request(control, f"SIGNAL {token} KILL") != "OK":
            return 107
        victim.wait(timeout=5)
        if _request(control, f"RELEASE {token}") != "OK 0":
            return 109
        (directory / "escalated").write_text("yes")
        return 0

    if mode == "control-deadlines":
        size = struct.calcsize("ll")
        receive = struct.unpack(
            "ll",
            control.getsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, size),
        )
        send = struct.unpack(
            "ll",
            control.getsockopt(socket.SOL_SOCKET, socket.SO_SNDTIMEO, size),
        )
        receive_ms = receive[0] * 1000 + receive[1] // 1000
        send_ms = send[0] * 1000 + send[1] // 1000
        (directory / "control-deadlines").write_text(
            f"{receive_ms} {send_ms}\n",
        )
        return 0

    return 96


def _host_payload(arguments: list[str]) -> int:
    Path(arguments[0]).write_text("started\n")
    return 0


def _read_host_ready(path: Path, timeout: float = 5) -> int:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            words = path.read_text().split()
            if len(words) == 3 and words[:2] == ["READY", "1"]:
                return int(words[2])
        except (FileNotFoundError, ValueError):
            pass
        time.sleep(0.01)
    raise AssertionError(f"{path} did not publish child-host readiness")


def _runfiles_guard() -> Path:
    runfiles = os.environ.get("RUNFILES_DIR") or os.environ.get("TEST_SRCDIR")
    workspace = os.environ.get("TEST_WORKSPACE", "_main")
    if runfiles:
        workspace_root = Path(runfiles) / workspace
        for relative in (Path("lean/process_guard"), Path("process_guard")):
            candidate = workspace_root / relative
            if candidate.is_file():
                return candidate
    candidate = Path(__file__).with_name("process_guard")
    if candidate.is_file():
        return candidate
    raise RuntimeError("could not locate the process_guard test data")


def _read_pid(path: Path, timeout: float = 5) -> int:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            return int(path.read_text())
        except (FileNotFoundError, ValueError):
            time.sleep(0.01)
    raise AssertionError(f"{path} was not written")


def _wait_for(path: Path, timeout: float = 5) -> None:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if path.exists():
            return
        time.sleep(0.01)
    raise AssertionError(f"{path} was not written")


def _is_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def _wait_gone(pid: int, timeout: float = 5) -> None:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if not _is_alive(pid):
            return
        time.sleep(0.02)
    raise AssertionError(f"process {pid} remained alive")


def _kill_group(pid: int) -> None:
    try:
        os.killpg(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def _kill_process(pid: int) -> None:
    try:
        os.kill(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


class ProcessGuardTest(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory(prefix="process-guard-test-")
        self.directory = Path(self.temporary.name)
        self.guard = _runfiles_guard()
        self.processes: list[subprocess.Popen] = []
        self.victim_pids: list[int] = []
        self.descendant_pids: list[int] = []

    def tearDown(self) -> None:
        for process in self.processes:
            if process.poll() is None:
                process.kill()
                try:
                    process.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    pass
        for pid in self.victim_pids:
            _kill_group(pid)
        for pid in self.descendant_pids:
            _kill_process(pid)
        self.temporary.cleanup()

    def launch(
        self,
        mode: str,
        *,
        command: list[str] | None = None,
        control_fd: int = 3,
        environment: dict[str, str] | None = None,
        startup_heartbeat_timeout_ms: int = 70000,
        heartbeat_timeout_ms: int = 30000,
        credential_mode: int = 0o700,
        linked_bootstrap: bool = False,
        nofile_limit: tuple[int, int] | None = None,
        ignore_sigchld: bool = False,
        pass_fds: tuple[int, ...] = (),
    ) -> subprocess.Popen:
        lifetime_lock = self.directory / "lifetime.lock"
        retire_request = self.directory / "retire.request"
        operation_leases = self.directory / "operation-leases"
        operation_leases.mkdir(mode=0o700, exist_ok=True)
        operation_leases.chmod(0o700)
        credentials = self.directory / "credentials"
        credentials.mkdir(mode=credential_mode, exist_ok=True)
        credentials.chmod(credential_mode)
        if linked_bootstrap:
            bootstrap_source = (self.directory / "bootstrap.source").open("w+t")
            os.fchmod(bootstrap_source.fileno(), 0o600)
        else:
            bootstrap_source = tempfile.TemporaryFile(mode="w+t")
        with bootstrap_source:
            bootstrap_source.write("example.token=guard-test-secret\n")
            bootstrap_source.flush()
            os.fsync(bootstrap_source.fileno())
            bootstrap_source.seek(0)
            daemon_command = command or [
                sys.executable,
                str(Path(__file__).resolve()),
                "--helper",
                mode,
                str(self.directory),
            ]
            process = subprocess.Popen(
                [
                    str(self.guard),
                    "--control-fd",
                    str(control_fd),
                    "--bootstrap-fd",
                    "0",
                    "--control-request-timeout-ms",
                    "321",
                    "--startup-heartbeat-timeout-ms",
                    str(startup_heartbeat_timeout_ms),
                    "--heartbeat-timeout-ms",
                    str(heartbeat_timeout_ms),
                    "--term-timeout-ms",
                    "75",
                    "--kill-timeout-ms",
                    "1500",
                    "--lifetime-lock",
                    str(lifetime_lock),
                    "--retire-request",
                    str(retire_request),
                    "--operation-leases",
                    str(operation_leases),
                    "--credential-directory",
                    str(credentials),
                    "--",
                    *daemon_command,
                ],
                env=environment,
                stdin=bootstrap_source,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                pass_fds=pass_fds,
                preexec_fn=(
                    None
                    if nofile_limit is None and not ignore_sigchld
                    else lambda: _configure_guard_process(
                        nofile_limit,
                        ignore_sigchld,
                    )
                ),
            )
        self.processes.append(process)
        return process

    def assert_exit(self, process: subprocess.Popen, expected: int) -> tuple[str, str]:
        stdout, stderr = process.communicate(timeout=8)
        self.assertEqual(
            expected,
            process.returncode,
            f"stdout:\n{stdout}\nstderr:\n{stderr}",
        )
        return stdout, stderr

    def test_daemon_exit_kills_registered_group_with_term_kill_escalation(self) -> None:
        process = self.launch("exit-with-registered-group")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "registered")

        self.assert_exit(process, HELPER_EXIT)
        _wait_gone(victim_pid)

    def test_reaped_daemon_leader_does_not_leave_same_group_child_alive(self) -> None:
        process = self.launch("exit-with-same-group-child")
        daemon_pid = _read_pid(self.directory / "daemon.pid")
        descendant_pid = _read_pid(self.directory / "same-group-child.pid")
        self.descendant_pids.append(descendant_pid)
        self.assertEqual(daemon_pid, os.getpgid(descendant_pid))

        self.assert_exit(process, HELPER_EXIT)
        _wait_gone(descendant_pid)

    def test_control_socket_eof_terminates_a_still_running_daemon(self) -> None:
        process = self.launch("close-control")
        daemon_pid = _read_pid(self.directory / "daemon.pid")

        self.assert_exit(process, EOF_EXIT)
        _wait_gone(daemon_pid)

    def test_control_eof_clears_credentials_before_releasing_lifetime(self) -> None:
        process = self.launch("close-control-with-credentials")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "credentials-ready")
        secret = self.directory / "credentials" / "secret.json"
        bootstrap = self.directory / "credentials" / "bootstrap"
        link = self.directory / "credentials" / "outside-link"
        outside = self.directory / "outside-credential-target"
        self.assertTrue(secret.exists())
        self.assertTrue(bootstrap.exists())
        self.assertTrue(link.is_symlink())

        deadline = time.monotonic() + 8
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            while True:
                try:
                    fcntl.flock(
                        lifetime.fileno(),
                        fcntl.LOCK_EX | fcntl.LOCK_NB,
                    )
                    break
                except BlockingIOError:
                    if time.monotonic() >= deadline:
                        self.fail("guard did not release the lifetime lock")
                    time.sleep(0.01)

            self.assertFalse(secret.exists())
            self.assertFalse(bootstrap.exists())
            self.assertFalse(os.path.lexists(link))
            self.assertEqual("unchanged", outside.read_text())
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

        self.assert_exit(process, EOF_EXIT)
        _wait_gone(victim_pid)

    def test_credential_cleanup_error_is_logged_and_does_not_hang(self) -> None:
        process = self.launch("close-control-with-invalid-credential-entry")
        _wait_for(self.directory / "credentials-ready")

        _, stderr = self.assert_exit(process, EOF_EXIT)

        self.assertIn("could not remove runtime credential", stderr)
        self.assertTrue(
            (self.directory / "credentials" / "unexpected-directory").is_dir(),
        )
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_invalid_credential_directory_prevents_daemon_start(self) -> None:
        process = self.launch("count-once", credential_mode=0o755)

        _, stderr = self.assert_exit(process, EOF_EXIT)

        self.assertIn("could not bind private credential directory", stderr)
        self.assertFalse((self.directory / "starts").exists())

    def test_bootstrap_is_not_materialized_without_lifetime_ownership(self) -> None:
        lifetime_path = self.directory / "lifetime.lock"
        lifetime_path.touch(mode=0o600)
        with lifetime_path.open("r+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)

            process = self.launch("count-once")
            _, stderr = self.assert_exit(process, EOF_EXIT)

            self.assertIn("could not acquire lifetime lock", stderr)
            self.assertEqual([], list((self.directory / "credentials").iterdir()))
            self.assertFalse((self.directory / "starts").exists())
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_linked_bootstrap_source_is_rejected(self) -> None:
        process = self.launch("count-once", linked_bootstrap=True)

        _, stderr = self.assert_exit(process, EOF_EXIT)

        self.assertIn("could not materialize daemon bootstrap", stderr)
        self.assertTrue((self.directory / "bootstrap.source").is_file())
        self.assertEqual([], list((self.directory / "credentials").iterdir()))
        self.assertFalse((self.directory / "starts").exists())

    def test_control_eof_ignores_a_stale_operation_lease(self) -> None:
        process = self.launch("close-control-with-active-lease")
        daemon_pid = _read_pid(self.directory / "daemon.pid")
        _wait_for(self.directory / "retire-pending")

        self.assert_exit(process, EOF_EXIT)
        _wait_gone(daemon_pid)

    def test_daemon_death_ignores_a_stale_operation_lease(self) -> None:
        process = self.launch("exit-with-active-lease")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "retire-pending")

        self.assert_exit(process, HELPER_EXIT)
        _wait_gone(victim_pid)

    def test_signal_to_guard_cleans_daemon_and_registered_groups(self) -> None:
        process = self.launch("register-and-wait")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "registered")

        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            with self.assertRaises(BlockingIOError):
                fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        os.kill(process.pid, signal.SIGTERM)
        self.assert_exit(process, 128 + signal.SIGTERM)
        _wait_gone(victim_pid)
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_startup_without_a_heartbeat_retires_daemon_children_and_lock(self) -> None:
        process = self.launch(
            "register-and-wait",
            startup_heartbeat_timeout_ms=3_000,
            heartbeat_timeout_ms=200,
        )
        daemon_pid = _read_pid(self.directory / "daemon.pid")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "registered")
        (self.directory / "operation-leases" / "active").touch(mode=0o600)
        (self.directory / "retire.request").touch(mode=0o600)

        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            with self.assertRaises(BlockingIOError):
                fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("daemon heartbeat timed out", stderr)
        _wait_gone(daemon_pid)
        _wait_gone(victim_pid)
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_missing_steady_state_heartbeat_retires_ready_generation(self) -> None:
        process = self.launch(
            "ping-once-and-wait",
            heartbeat_timeout_ms=250,
        )
        daemon_pid = _read_pid(self.directory / "daemon.pid")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "heartbeat-started")

        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("daemon heartbeat timed out", stderr)
        _wait_gone(daemon_pid)
        _wait_gone(victim_pid)

    def test_ongoing_heartbeats_renew_the_steady_state_lease(self) -> None:
        process = self.launch(
            "ping-until-exit",
            heartbeat_timeout_ms=RENEWAL_LEASE_MS,
        )

        self.assert_exit(process, HELPER_EXIT)
        self.assertGreater(
            int((self.directory / "heartbeat-count").read_text()),
            10,
        )

    def test_owner_private_retire_request_cleans_generation_without_a_pid(self) -> None:
        process = self.launch("register-and-wait")
        daemon_pid = _read_pid(self.directory / "daemon.pid")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "registered")

        (self.directory / "retire.request").touch(mode=0o600)

        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("generation retirement requested", stderr)
        _wait_gone(daemon_pid)
        _wait_gone(victim_pid)
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_symlink_retire_request_is_never_followed_and_fails_closed(self) -> None:
        process = self.launch("register-and-wait")
        daemon_pid = _read_pid(self.directory / "daemon.pid")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "registered")
        outside = self.directory / "outside"
        outside.write_text("unchanged")
        (self.directory / "retire.request").symlink_to(outside)

        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("invalid retire request", stderr)
        _wait_gone(daemon_pid)
        _wait_gone(victim_pid)
        self.assertEqual("unchanged", outside.read_text())
        self.assertTrue((self.directory / "retire.request").is_symlink())

    def test_retirement_waits_for_every_operation_lease_to_be_removed(self) -> None:
        process = self.launch("register-and-wait")
        daemon_pid = _read_pid(self.directory / "daemon.pid")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "registered")
        lease = self.directory / "operation-leases" / "active"
        lease.touch(mode=0o600)
        (self.directory / "retire.request").touch(mode=0o600)

        time.sleep(0.2)
        self.assertIsNone(process.poll())
        self.assertTrue(_is_alive(daemon_pid))
        self.assertTrue(_is_alive(victim_pid))

        lease.unlink()
        self.assert_exit(process, EOF_EXIT)
        _wait_gone(daemon_pid)
        _wait_gone(victim_pid)

    def test_unexpected_lease_entry_is_busy_and_never_followed(self) -> None:
        process = self.launch("register-and-wait")
        daemon_pid = _read_pid(self.directory / "daemon.pid")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "registered")
        outside = self.directory / "outside-lease-target"
        outside.write_text("unchanged")
        lease = self.directory / "operation-leases" / "unexpected"
        lease.symlink_to(outside)
        (self.directory / "retire.request").touch(mode=0o600)

        time.sleep(0.2)
        self.assertIsNone(process.poll())
        self.assertEqual("unchanged", outside.read_text())

        lease.unlink()
        self.assert_exit(process, EOF_EXIT)
        _wait_gone(daemon_pid)
        _wait_gone(victim_pid)
        self.assertEqual("unchanged", outside.read_text())

    def test_invalid_lease_directory_fails_safe_until_repaired(self) -> None:
        process = self.launch("register-and-wait")
        daemon_pid = _read_pid(self.directory / "daemon.pid")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "registered")
        operation_leases = self.directory / "operation-leases"
        operation_leases.chmod(0o755)
        (self.directory / "retire.request").touch(mode=0o600)

        time.sleep(0.2)
        self.assertIsNone(process.poll())

        operation_leases.chmod(0o700)
        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("invalid operation lease directory", stderr)
        _wait_gone(daemon_pid)
        _wait_gone(victim_pid)

    def test_unregister_releases_group_from_guard_ownership(self) -> None:
        process = self.launch("unregister")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)

        self.assert_exit(process, 0)
        self.assertTrue(_is_alive(victim_pid))

    def test_daemon_cannot_register_its_own_process_group(self) -> None:
        process = self.launch("invalid-registration")
        self.assert_exit(process, 0)

        response = (self.directory / "response").read_text()
        self.assertEqual(f"ERROR {errno.EPERM}", response)

    def test_guard_never_restarts_the_command(self) -> None:
        process = self.launch("count-once")
        self.assert_exit(process, 17)

        self.assertEqual(["started"], (self.directory / "starts").read_text().splitlines())

    def test_spawn_control_descriptor_collision_cases(self) -> None:
        for control_fd in (0, 3, 5):
            with self.subTest(control_fd=control_fd):
                process = self.launch("ping-and-exit", control_fd=control_fd)
                self.assert_exit(process, 0)

    def test_spawn_replaces_guard_environment_and_preserves_other_entries(self) -> None:
        environment = os.environ.copy()
        environment[CONTROL_FD_ENV] = "999"
        environment[PROTOCOL_ENV] = "999"
        environment["PROCESS_TEST_SENTINEL"] = "preserved"

        process = self.launch("record-environment", environment=environment)

        self.assert_exit(process, 0)
        self.assertEqual(
            "preserved",
            (self.directory / "inherited-environment").read_text(),
        )

    def test_direct_spawn_filters_only_nix_shell_lifetime_temporaries(self) -> None:
        environment = os.environ.copy()
        nix_build_top = str(self.directory)
        environment["NIX_BUILD_TOP"] = nix_build_top
        environment["TEMP"] = nix_build_top
        environment["TMP"] = "/persistent-tmp"
        environment["TMPDIR"] = nix_build_top

        process = self.launch("record-nix-environment", environment=environment)

        self.assert_exit(process, 0)
        self.assertEqual(
            "NIX_BUILD_TOP=<absent>\n"
            "TEMP=<absent>\n"
            "TMP=/persistent-tmp\n"
            "TMPDIR=<absent>\n",
            (self.directory / "inherited-nix-environment").read_text(),
        )

    def test_spawnp_resolves_the_daemon_command_through_path(self) -> None:
        executable_name = "process-spawn-path-helper"
        (self.directory / executable_name).symlink_to(sys.executable)
        environment = os.environ.copy()
        environment["PATH"] = os.pathsep.join(
            [str(self.directory), environment.get("PATH", "")],
        )
        process = self.launch(
            "count-once",
            command=[
                executable_name,
                str(Path(__file__).resolve()),
                "--helper",
                "count-once",
                str(self.directory),
            ],
            environment=environment,
        )

        self.assert_exit(process, 17)
        self.assertEqual(
            ["started"],
            (self.directory / "starts").read_text().splitlines(),
        )

    def test_spawn_restores_sigpipe_default(self) -> None:
        process = self.launch(
            "unused",
            command=["/bin/sh", "-c", "kill -PIPE $$; exit 42"],
        )

        self.assert_exit(process, 128 + signal.SIGPIPE)

    def test_spawn_failure_releases_generation_resources(self) -> None:
        process = self.launch(
            "unused",
            command=[str(self.directory / "missing-daemon")],
        )

        stdout, stderr = process.communicate(timeout=8)
        # POSIX permits an exec failure to surface either from posix_spawnp
        # itself or as a successfully spawned child exiting with status 127.
        self.assertIn(
            process.returncode,
            (EOF_EXIT, 127),
            f"stdout:\n{stdout}\nstderr:\n{stderr}",
        )
        if process.returncode == EOF_EXIT:
            self.assertIn("could not start daemon", stderr)
        self.assertEqual([], list((self.directory / "credentials").iterdir()))
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_child_host_executes_only_after_registration_and_gate_release(self) -> None:
        process = self.launch("child-host-gate")

        self.assert_exit(process, 0)
        self.assertEqual(
            "yes",
            (self.directory / "registered-before-release").read_text(),
        )
        self.assertEqual(
            "started\n",
            (self.directory / "host-command-ran").read_text(),
        )

    def test_child_host_control_eof_exits_without_executing_command(self) -> None:
        process = self.launch("child-host-eof")

        self.assert_exit(process, 0)
        self.assertEqual(
            "125",
            (self.directory / "host-eof-status").read_text(),
        )
        self.assertFalse((self.directory / "host-eof-command-ran").exists())

    def test_protocol_signals_escalate_a_term_resistant_registered_group(self) -> None:
        process = self.launch("signal-escalation")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)

        self.assert_exit(process, 0)
        self.assertEqual("yes", (self.directory / "escalated").read_text())
        _wait_gone(victim_pid)

    def test_daemon_control_requests_have_kernel_receive_and_send_deadlines(self) -> None:
        process = self.launch("control-deadlines")

        self.assert_exit(process, 0)
        receive_ms, send_ms = map(
            int,
            (self.directory / "control-deadlines").read_text().split(),
        )
        self.assertGreater(receive_ms, 0)
        self.assertGreater(send_ms, 0)
        self.assertLessEqual(receive_ms, 321)
        self.assertLessEqual(send_ms, 321)


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "--helper":
        # Let process exit close the control socket for normal daemon exits.
        control = socket.socket(fileno=int(os.environ[CONTROL_FD_ENV]))
        os._exit(_helper(sys.argv[2:], control))
    if len(sys.argv) >= 2 and sys.argv[1] == "--host-payload":
        raise SystemExit(_host_payload(sys.argv[2:]))
    unittest.main()
