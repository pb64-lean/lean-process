"""Process-guard launch, protocol, containment, and resource-lifetime tests."""

import ctypes
import errno
import fcntl
import os
from pathlib import Path
import resource
import select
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


# The Bazel Python distribution omits the optional pidfd bindings.
_libc = ctypes.CDLL(None, use_errno=True)


def _checked(result: int) -> int:
    if result < 0:
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))
    return result


def _send_signal(descriptor: int, number: int) -> None:
    _checked(_libc.pidfd_send_signal(descriptor, number, None, 0))


def _publish_target(channel: socket.socket, name: str) -> None:
    # Bind our own identity before publishing readiness. The runner never has
    # to open a pidfd by a potentially stale number read from a file.
    descriptor = _checked(_libc.pidfd_open(os.getpid(), 0))
    try:
        socket.send_fds(channel, [name.encode()], [descriptor])
    finally:
        os.close(descriptor)


def _victim(directory: Path, channel: socket.socket, name: str, move: bool) -> None:
    # Retain evidence even when TERM is deliberately nonfatal. USR1 lets
    # negative tests synchronize with a live recipient after the guard exits.
    watched = {signal.SIGTERM, signal.SIGUSR1}
    signal.pthread_sigmask(signal.SIG_BLOCK, watched)
    signals = os.open(directory / f"{name}.signals", os.O_WRONLY | os.O_CREAT, 0o600)
    _publish_target(channel, name)
    (directory / f"{name}.pid").write_text(str(os.getpid()))
    if move:
        _wait_for(directory / "move")
        os.setpgid(0, os.getsid(0))
        (directory / "moved").touch()
    while True:
        number = signal.sigwait(watched)
        # If USR1 wins selection over an already pending TERM, record both
        # before acknowledging USR1 so it cannot hide a prior delivery.
        observed = [number]
        if number == signal.SIGUSR1 and signal.SIGTERM in signal.sigpending():
            observed.append(signal.sigwait({signal.SIGTERM}))
        os.write(signals, bytes(observed))


def _spawn_victim(
    directory: Path,
    channel: socket.socket,
    name: str = "victim",
    *,
    same_group: bool = False,
    move: bool = False,
) -> subprocess.Popen:
    process = subprocess.Popen(
        [
            sys.executable,
            str(Path(__file__).resolve()),
            "--victim",
            str(directory),
            str(channel.fileno()),
            name,
            "move" if move else "stay",
        ],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        pass_fds=(channel.fileno(),),
        start_new_session=not same_group and not move,
        process_group=0 if move else None,
    )
    try:
        if _read_pid(directory / f"{name}.pid") != process.pid:
            raise AssertionError("victim identity mismatch")
    except BaseException:
        process.kill()
        process.wait(timeout=2)
        raise
    return process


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
    fsize_limit: int | None,
    ignore_sigchld: bool,
) -> None:
    if nofile_limit is not None:
        resource.setrlimit(resource.RLIMIT_NOFILE, nofile_limit)
    if fsize_limit is not None:
        resource.setrlimit(resource.RLIMIT_FSIZE, (fsize_limit, fsize_limit))
    if ignore_sigchld:
        signal.signal(signal.SIGCHLD, signal.SIG_IGN)


def _helper(arguments: list[str], control: socket.socket) -> int:
    mode = arguments[0]
    directory = Path(arguments[1])
    if os.environ.get(PROTOCOL_ENV) != "2":
        return 91
    control.settimeout(5)
    if len(arguments) > 2:
        channel = socket.socket(fileno=int(arguments[2]))
        _publish_target(channel, "daemon")

    if mode == "exit-with-registered-group":
        victim = _spawn_victim(directory, channel)
        try:
            token = _register(control, victim.pid)
        except RuntimeError:
            return 92
        (directory / "registered").write_text(token)
        os._exit(HELPER_EXIT)

    if mode == "exit-with-same-group-child":
        child = _spawn_victim(directory, channel, "descendant", same_group=True)
        if os.getpgid(child.pid) != os.getpid():
            return 119
        os._exit(HELPER_EXIT)

    if mode == "close-control":
        control.close()
        while True:
            time.sleep(1)

    if mode == "close-control-with-credentials":
        victim = _spawn_victim(directory, channel)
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
        (directory / "operation-leases" / "active").touch(mode=0o600)
        (directory / "retire.request").touch(mode=0o600)
        (directory / "retire-pending").write_text("yes")
        control.close()
        while True:
            time.sleep(1)

    if mode == "exit-with-active-lease":
        victim = _spawn_victim(directory, channel)
        try:
            _register(control, victim.pid)
        except RuntimeError:
            return 113
        (directory / "operation-leases" / "active").touch(mode=0o600)
        (directory / "retire.request").touch(mode=0o600)
        (directory / "retire-pending").write_text("yes")
        os._exit(HELPER_EXIT)

    if mode == "register-and-wait":
        victim = _spawn_victim(directory, channel)
        try:
            token = _register(control, victim.pid)
        except RuntimeError:
            return 93
        (directory / "registered").write_text(token)
        while True:
            time.sleep(1)

    if mode == "ping-once-and-wait":
        victim = _spawn_victim(directory, channel)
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
        victim = _spawn_victim(directory, channel)
        try:
            token = _prepare_registration(control, victim.pid)
        except RuntimeError:
            return 116
        (directory / "tentative").write_text(token)
        control.close()
        while True:
            time.sleep(1)

    if mode == "registered-leader-exit-descendant":
        leader = os.fork()
        if leader == 0:
            control.close()
            os.setsid()
            _publish_target(channel, "leader")
            _spawn_victim(directory, channel, "descendant", same_group=True)
            (directory / "leader-ready").touch()
            _wait_for(directory / "exit-leader")
            os._exit(0)
        _wait_for(directory / "leader-ready")
        _register(control, leader)
        (directory / "exit-leader").touch()
        if os.waitpid(leader, 0)[1] != 0:
            return 118
        (directory / "leader-reaped").write_text("yes\n")
        return HELPER_EXIT

    if mode == "traced-stop":
        # A ptrace stop is reported to our parent even with just WNOHANG.
        _checked(_libc.ptrace(0, 0, None, None))  # PTRACE_TRACEME
        if _request(control, "PING") != "OK":
            return 121
        os.kill(os.getpid(), signal.SIGSTOP)
        return 122

    if mode == "daemon-leaves-group":
        # Ensure the guard has bound its daemon pidfd before moving out of
        # the daemon's original group and into the session leader's group.
        if _request(control, "PING") != "OK":
            return 120
        os.setpgid(0, os.getsid(0))
        control.close()
        (directory / "moved").touch()
        _wait_for(directory / "exit-daemon")
        return HELPER_EXIT

    if mode == "registered-leader-leaves-group":
        victim = _spawn_victim(directory, channel, move=True)
        token = _register(control, victim.pid)
        (directory / "move").touch()
        _wait_for(directory / "moved")
        response = _request(control, f"RELEASE {token}")
        (directory / "response").write_text(response)
        return HELPER_EXIT

    if mode == "register-nonleader":
        child = os.fork()
        if child == 0:
            _publish_target(channel, "nonleader")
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
        victim = _spawn_victim(directory, channel)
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
        victim = _spawn_victim(directory, channel)
        try:
            token = _register(control, victim.pid)
        except RuntimeError:
            return 104
        if _request(control, f"SIGNAL {token} TERM") != "OK":
            return 105
        _wait_signals(directory, bytes([signal.SIGTERM]))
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


class _Targets:
    """Pidfds published by the test helpers themselves, including on failures."""

    def __init__(self) -> None:
        self.reader, self.writer = socket.socketpair(type=socket.SOCK_SEQPACKET)
        self.pending: dict[str, int] = {}

    def _receive(self) -> int | None:
        # Python 3.12's recv_fds ignores the supplied flags.
        name, ancillary, _, _ = self.reader.recvmsg(
            64, socket.CMSG_SPACE(struct.calcsize("i")), socket.MSG_CMSG_CLOEXEC,
        )
        if not name:
            return None
        [(level, kind, data)] = ancillary
        if (level, kind) != (socket.SOL_SOCKET, socket.SCM_RIGHTS):
            raise AssertionError("missing target pidfd")
        descriptor, = struct.unpack("i", data)
        self.pending[name.decode()] = descriptor
        return descriptor

    def get(self, name: str) -> int:
        self.reader.settimeout(5)
        while name not in self.pending:
            if self._receive() is None:
                raise AssertionError(f"{name} did not publish its pidfd")
        return self.pending[name]

    def is_alive(self, name: str) -> bool:
        return not select.select([self.get(name)], [], [], 0)[0]

    def wait_gone(self, name: str) -> None:
        # POLLIN marks exit, POLLHUP marks reaping. Requiring the latter
        # also catches unreaped zombies, matching a successful waitpid.
        descriptor = self.get(name)
        poll = select.poll()
        poll.register(descriptor, 0)
        if poll.poll(5000) != [(descriptor, select.POLLHUP)]:
            raise AssertionError(f"{name} remained alive or unreaped")
        os.close(self.pending.pop(name))

    @staticmethod
    def _kill(descriptor: int) -> None:
        try:
            if not select.select([descriptor], [], [], 0)[0]:
                _send_signal(descriptor, signal.SIGKILL)
        except ProcessLookupError:
            pass

    def close(self) -> None:
        # A helper may already have forked a child that has yet to publish.
        # Only EOF after the last inherited writer closes ends the drain.
        self.writer.close()
        with self.reader:
            self.reader.settimeout(5)
            try:
                for descriptor in self.pending.values():
                    self._kill(descriptor)
                while (descriptor := self._receive()) is not None:
                    self._kill(descriptor)
                for name in list(self.pending):
                    self.wait_gone(name)
            finally:
                for descriptor in self.pending.values():
                    os.close(descriptor)


def _wait_signals(directory: Path, expected: bytes) -> None:
    deadline = time.monotonic() + 5
    while time.monotonic() < deadline:
        observed = (directory / "victim.signals").read_bytes()
        if observed:
            if observed != expected:
                raise AssertionError(f"expected signals {list(expected)}, got {list(observed)}")
            return
        time.sleep(0.01)
    raise AssertionError(f"victim did not receive signals {list(expected)}")


class ProcessGuardTest(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory(prefix="process-guard-test-")
        self.directory = Path(self.temporary.name)
        self.guard = _runfiles_guard()
        self.processes: list[subprocess.Popen] = []
        self.targets = _Targets()

    def tearDown(self) -> None:
        for process in self.processes:
            if process.poll() is None:
                process.kill()
                try:
                    process.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    pass
        self.targets.close()
        self.temporary.cleanup()

    def launch(
        self,
        mode: str,
        *,
        command: list[str] | None = None,
        cwd: Path | None = None,
        control_fd: int = 3,
        environment: dict[str, str] | None = None,
        startup_heartbeat_timeout_ms: int = 70000,
        heartbeat_timeout_ms: int = 30000,
        credential_mode: int = 0o700,
        lifetime_lock: Path | None = None,
        linked_bootstrap: bool = False,
        nofile_limit: tuple[int, int] | None = None,
        fsize_limit: int | None = None,
        ignore_sigchld: bool = False,
        pass_fds: tuple[int, ...] = (),
        track: bool = False,
        term_timeout_ms: int = 75,
        kill_timeout_ms: int = 1500,
        stderr: int = subprocess.PIPE,
    ) -> subprocess.Popen:
        if lifetime_lock is None:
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
            if track:
                channel = self.targets.writer.fileno()
                daemon_command.append(str(channel))
                pass_fds = (*pass_fds, channel)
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
                    str(term_timeout_ms),
                    "--kill-timeout-ms",
                    str(kill_timeout_ms),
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
                cwd=cwd,
                env=environment,
                stdin=bootstrap_source,
                stdout=subprocess.PIPE,
                stderr=stderr,
                text=True,
                pass_fds=pass_fds,
                preexec_fn=(
                    None
                    if nofile_limit is None and fsize_limit is None and not ignore_sigchld
                    else lambda: _configure_guard_process(
                        nofile_limit,
                        fsize_limit,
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
        process = self.launch("exit-with-registered-group", track=True)
        _wait_for(self.directory / "registered")

        self.assert_exit(process, HELPER_EXIT)
        self.targets.wait_gone("victim")

    def test_reaped_daemon_leader_does_not_leave_same_group_child_alive(self) -> None:
        process = self.launch("exit-with-same-group-child", track=True)

        self.assert_exit(process, HELPER_EXIT)
        self.targets.wait_gone("descendant")

    def test_control_socket_eof_terminates_a_still_running_daemon(self) -> None:
        process = self.launch("close-control", track=True)

        self.assert_exit(process, EOF_EXIT)
        self.targets.wait_gone("daemon")

    def assert_retains_custody(self, process: subprocess.Popen, target: str) -> None:
        # Observe the KILL deadline to distinguish retention from a grace period.
        self.assertTrue(select.select([process.stderr], [], [], 4)[0])
        self.assertIn("retaining exact custody", process.stderr.readline())
        self.assertIsNone(process.poll())
        self.assertTrue(self.targets.is_alive(target))
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            with self.assertRaises(BlockingIOError):
                fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)

    def test_empty_daemon_group_requires_daemon_reaping(self) -> None:
        process = self.launch("daemon-leaves-group", track=True, kill_timeout_ms=100)
        _wait_for(self.directory / "moved")

        self.assert_retains_custody(process, "daemon")
        (self.directory / "exit-daemon").touch()
        self.assert_exit(process, EOF_EXIT)
        self.targets.wait_gone("daemon")

    def test_empty_registered_group_requires_leader_exit(self) -> None:
        process = self.launch("registered-leader-leaves-group", track=True, kill_timeout_ms=100)
        self.targets.wait_gone("daemon")
        self.assertEqual("OK 1", (self.directory / "response").read_text())

        self.assert_retains_custody(process, "victim")
        _send_signal(self.targets.get("victim"), signal.SIGKILL)
        self.assert_exit(process, HELPER_EXIT)
        self.targets.wait_gone("victim")

    def test_control_eof_clears_credentials_before_releasing_lifetime(self) -> None:
        process = self.launch("close-control-with-credentials", track=True)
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
        self.targets.wait_gone("victim")

    def test_credential_cleanup_error_is_logged_and_does_not_hang(self) -> None:
        process = self.launch("close-control-with-invalid-credential-entry", track=True)
        _wait_for(self.directory / "credentials-ready")

        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.targets.wait_gone("daemon")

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

    def test_rejects_lifetime_lock_inside_credentials_before_generation_effects(self) -> None:
        credentials = self.directory / "credentials"
        credentials.mkdir(mode=0o700)
        lock = credentials / "lifetime.lock"
        alias = self.directory / "alias"
        alias.symlink_to(credentials, target_is_directory=True)
        for candidate, status in (
            (lock, 2),
            (Path(os.path.relpath(lock)), EOF_EXIT),
            (self.directory / "operation-leases" / ".." / "credentials" / lock.name, EOF_EXIT),
            (alias / lock.name, EOF_EXIT),
        ):
            with self.subTest(path=candidate):
                process = self.launch("count-once", lifetime_lock=candidate)
                _, stderr = self.assert_exit(process, status)
                self.assertIn("lifetime-lock" if status == 2 else "lifetime lock", stderr)
                self.assertEqual([], list(credentials.iterdir()))
                self.assertFalse((self.directory / "starts").exists())

    def test_rejects_relative_locks_from_inside_credentials(self) -> None:
        nested = self.directory / "credentials" / "nested"
        nested.mkdir(mode=0o700, parents=True)
        for candidate in (Path("lock"), Path("../lock")):
            with self.subTest(path=candidate):
                process = self.launch("count-once", cwd=nested, lifetime_lock=candidate)
                _, stderr = self.assert_exit(process, EOF_EXIT)
                self.assertIn("could not acquire lifetime lock", stderr)
                self.assertFalse((nested / candidate).exists())
                self.assertFalse((self.directory / "starts").exists())

    def test_rejects_lock_hardlinked_to_a_credential(self) -> None:
        credentials = self.directory / "credentials"
        credentials.mkdir(mode=0o700)
        secret = credentials / "secret"
        secret.write_bytes(b"untouched")
        lock = self.directory / "lifetime.lock"
        os.link(secret, lock)
        process = self.launch("count-once", lifetime_lock=lock)
        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("could not acquire lifetime lock", stderr)
        self.assertFalse((self.directory / "starts").exists())
        self.assertTrue(lock.samefile(secret))
        self.assertEqual(b"untouched", secret.read_bytes())

    def test_relative_lifetime_lock_outside_credentials_is_preserved(self) -> None:
        lock = self.directory / "credentials.lock"
        lock.touch(mode=0o600)
        with lock.open("r+") as original:
            process = self.launch("count-once", lifetime_lock=Path(os.path.relpath(lock)))
            self.assert_exit(process, 17)
            self.assertTrue(os.path.samestat(os.fstat(original.fileno()), lock.stat()))
            self.assertEqual([], list((self.directory / "credentials").iterdir()))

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
        process = self.launch("close-control-with-active-lease", track=True)
        _wait_for(self.directory / "retire-pending")

        self.assert_exit(process, EOF_EXIT)
        self.targets.wait_gone("daemon")

    def test_daemon_death_ignores_a_stale_operation_lease(self) -> None:
        process = self.launch("exit-with-active-lease", track=True)
        _wait_for(self.directory / "retire-pending")

        self.assert_exit(process, HELPER_EXIT)
        self.targets.wait_gone("victim")

    def test_signal_to_guard_cleans_daemon_and_registered_groups(self) -> None:
        process = self.launch("register-and-wait", track=True)
        _wait_for(self.directory / "registered")

        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            with self.assertRaises(BlockingIOError):
                fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        process.terminate()
        self.assert_exit(process, 128 + signal.SIGTERM)
        self.targets.wait_gone("victim")
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_repeated_term_during_grace_does_not_interrupt_escalation(self) -> None:
        process = self.launch("register-and-wait", track=True, term_timeout_ms=1000)
        _wait_for(self.directory / "registered")

        process.terminate()
        _wait_signals(self.directory, bytes([signal.SIGTERM]))
        self.assertTrue(self.targets.is_alive("victim"))
        process.terminate()
        process.send_signal(signal.SIGHUP)
        self.assert_exit(process, 128 + signal.SIGTERM)
        self.targets.wait_gone("daemon")
        self.targets.wait_gone("victim")

    def test_traced_daemon_stop_is_not_cached_as_exit(self) -> None:
        process = self.launch("traced-stop", track=True, heartbeat_timeout_ms=500)
        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("daemon heartbeat timed out", stderr)
        self.targets.wait_gone("daemon")

    def test_full_regular_stderr_cannot_abort_heartbeat_termination(self) -> None:
        # Appending even one byte would send SIGXFSZ to the supervisor.
        limit = 4096
        with tempfile.TemporaryFile() as log:
            log.truncate(limit)
            log.seek(limit)
            process = self.launch(
                "ping-once-and-wait",
                track=True,
                heartbeat_timeout_ms=250,
                stderr=log.fileno(),
                fsize_limit=limit,
            )
            _wait_for(self.directory / "heartbeat-started")
            self.assert_exit(process, EOF_EXIT)
            self.targets.wait_gone("daemon")
            self.targets.wait_gone("victim")
            self.assertEqual([], list((self.directory / "credentials").iterdir()))
            log.seek(0)
            self.assertEqual(bytes(limit), log.read())

    def test_full_stderr_cannot_block_heartbeat_termination(self) -> None:
        reader, writer = os.pipe()
        with os.fdopen(reader, "rb"), os.fdopen(writer, "wb"):
            # Fill the pipe completely and leave its reader idle until exit.
            capacity = fcntl.fcntl(writer, fcntl.F_GETPIPE_SZ)
            self.assertEqual(capacity, os.write(writer, b"x" * capacity))
            process = self.launch(
                "ping-once-and-wait",
                track=True,
                heartbeat_timeout_ms=250,
                stderr=writer,
            )
            _wait_for(self.directory / "heartbeat-started")
            self.assert_exit(process, EOF_EXIT)
            self.assertTrue(os.get_blocking(writer))
            self.targets.wait_gone("daemon")
            self.targets.wait_gone("victim")

    def test_startup_without_a_heartbeat_retires_daemon_children_and_lock(self) -> None:
        process = self.launch(
            "register-and-wait",
            track=True,
            startup_heartbeat_timeout_ms=3_000,
            heartbeat_timeout_ms=200,
        )
        _wait_for(self.directory / "registered")
        (self.directory / "operation-leases" / "active").touch(mode=0o600)
        (self.directory / "retire.request").touch(mode=0o600)

        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            with self.assertRaises(BlockingIOError):
                fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("daemon heartbeat timed out", stderr)
        self.targets.wait_gone("daemon")
        self.targets.wait_gone("victim")
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_missing_steady_state_heartbeat_retires_ready_generation(self) -> None:
        process = self.launch(
            "ping-once-and-wait",
            track=True,
            heartbeat_timeout_ms=250,
        )
        _wait_for(self.directory / "heartbeat-started")

        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("daemon heartbeat timed out", stderr)
        self.targets.wait_gone("daemon")
        self.targets.wait_gone("victim")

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
        process = self.launch("register-and-wait", track=True)
        _wait_for(self.directory / "registered")

        (self.directory / "retire.request").touch(mode=0o600)

        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("generation retirement requested", stderr)
        self.targets.wait_gone("daemon")
        self.targets.wait_gone("victim")
        with (self.directory / "lifetime.lock").open("r+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_symlink_retire_request_is_never_followed_and_fails_closed(self) -> None:
        process = self.launch("register-and-wait", track=True)
        _wait_for(self.directory / "registered")
        outside = self.directory / "outside"
        outside.write_text("unchanged")
        (self.directory / "retire.request").symlink_to(outside)

        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("invalid retire request", stderr)
        self.targets.wait_gone("daemon")
        self.targets.wait_gone("victim")
        self.assertEqual("unchanged", outside.read_text())
        self.assertTrue((self.directory / "retire.request").is_symlink())

    def test_retirement_waits_for_every_operation_lease_to_be_removed(self) -> None:
        process = self.launch("register-and-wait", track=True)
        _wait_for(self.directory / "registered")
        lease = self.directory / "operation-leases" / "active"
        lease.touch(mode=0o600)
        (self.directory / "retire.request").touch(mode=0o600)

        time.sleep(0.2)
        self.assertIsNone(process.poll())
        self.assertTrue(self.targets.is_alive("daemon"))
        self.assertTrue(self.targets.is_alive("victim"))

        lease.unlink()
        self.assert_exit(process, EOF_EXIT)
        self.targets.wait_gone("daemon")
        self.targets.wait_gone("victim")

    def test_unexpected_lease_entry_is_busy_and_never_followed(self) -> None:
        process = self.launch("register-and-wait", track=True)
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
        self.targets.wait_gone("daemon")
        self.targets.wait_gone("victim")
        self.assertEqual("unchanged", outside.read_text())

    def test_invalid_lease_directory_fails_safe_until_repaired(self) -> None:
        process = self.launch("register-and-wait", track=True)
        _wait_for(self.directory / "registered")
        operation_leases = self.directory / "operation-leases"
        operation_leases.chmod(0o755)
        (self.directory / "retire.request").touch(mode=0o600)

        time.sleep(0.2)
        self.assertIsNone(process.poll())

        operation_leases.chmod(0o700)
        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("invalid operation lease directory", stderr)
        self.targets.wait_gone("daemon")
        self.targets.wait_gone("victim")

    def test_unregister_releases_group_from_guard_ownership(self) -> None:
        process = self.launch("unregister", track=True)

        self.assert_exit(process, 0)
        _send_signal(self.targets.get("victim"), signal.SIGUSR1)
        _wait_signals(self.directory, bytes([signal.SIGUSR1]))
        self.assertTrue(self.targets.is_alive("victim"))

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
        process = self.launch("signal-escalation", track=True)

        self.assert_exit(process, 0)
        self.assertEqual("yes", (self.directory / "escalated").read_text())
        self.targets.wait_gone("victim")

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
    if len(sys.argv) >= 2 and sys.argv[1] == "--victim":
        channel = socket.socket(fileno=int(sys.argv[3]))
        _victim(Path(sys.argv[2]), channel, sys.argv[4], sys.argv[5] == "move")
    if len(sys.argv) >= 2 and sys.argv[1] == "--host-payload":
        raise SystemExit(_host_payload(sys.argv[2:]))
    unittest.main()
