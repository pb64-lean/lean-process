import errno
import fcntl
import os
from pathlib import Path
import resource
import runpy
import unittest

_shared = runpy.run_path(
    str(Path(__file__).with_name("process_guard_integration_test.py")),
)
EOF_EXIT = _shared["EOF_EXIT"]
HELPER_EXIT = _shared["HELPER_EXIT"]
_is_alive = _shared["_is_alive"]
_read_pid = _shared["_read_pid"]
_wait_for = _shared["_wait_for"]
_wait_gone = _shared["_wait_gone"]


REQUIRED_OPEN_FILE_LIMIT = 4096 + 64


class FocusedProcessGuardPidfdTest(unittest.TestCase):
    # Reuse the pinned suite's launcher without inheriting/re-running its 31
    # cases in this focused production-v2 target.
    launch = _shared["ProcessGuardTest"].launch
    assert_exit = _shared["ProcessGuardTest"].assert_exit

    def setUp(self) -> None:
        _shared["ProcessGuardTest"].setUp(self)

    def tearDown(self) -> None:
        _shared["ProcessGuardTest"].tearDown(self)

    def test_soft_nofile_limit_is_raised_before_daemon_spawn(self) -> None:
        _, inherited_hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        if inherited_hard != resource.RLIM_INFINITY:
            self.assertGreaterEqual(inherited_hard, REQUIRED_OPEN_FILE_LIMIT)
        process = self.launch(
            "record-nofile",
            nofile_limit=(256, inherited_hard),
        )

        self.assert_exit(process, 0)
        soft, hard = map(
            int,
            (self.directory / "nofile-limit").read_text().split(),
        )
        self.assertGreaterEqual(soft, REQUIRED_OPEN_FILE_LIMIT)
        self.assertEqual(inherited_hard, hard)

    def test_inherited_descriptors_are_added_to_reserved_capacity(self) -> None:
        _, inherited_hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        inherited = [os.open(os.devnull, os.O_RDONLY) for _ in range(96)]
        try:
            process = self.launch(
                "record-nofile",
                nofile_limit=(256, inherited_hard),
                pass_fds=tuple(inherited),
            )
        finally:
            for descriptor in inherited:
                os.close(descriptor)

        self.assert_exit(process, 0)
        soft, hard = map(
            int,
            (self.directory / "nofile-limit").read_text().split(),
        )
        self.assertGreaterEqual(soft, REQUIRED_OPEN_FILE_LIMIT + 96)
        self.assertEqual(inherited_hard, hard)

    def test_insufficient_hard_nofile_limit_fails_before_generation_effects(self) -> None:
        process = self.launch(
            "count-once",
            nofile_limit=(256, 256),
        )

        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("could not reserve descriptor capacity", stderr)
        self.assertFalse((self.directory / "starts").exists())
        self.assertEqual([], list((self.directory / "credentials").iterdir()))
        with (self.directory / "lifetime.lock").open("a+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_inherited_descriptors_can_exhaust_the_hard_limit_preflight(self) -> None:
        inherited = [os.open(os.devnull, os.O_RDONLY) for _ in range(96)]
        dynamic_hard = REQUIRED_OPEN_FILE_LIMIT + 32
        try:
            process = self.launch(
                "count-once",
                nofile_limit=(256, dynamic_hard),
                pass_fds=tuple(inherited),
            )
        finally:
            for descriptor in inherited:
                os.close(descriptor)

        _, stderr = self.assert_exit(process, EOF_EXIT)
        self.assertIn("could not reserve descriptor capacity", stderr)
        self.assertFalse((self.directory / "starts").exists())
        self.assertEqual([], list((self.directory / "credentials").iterdir()))
        with (self.directory / "lifetime.lock").open("a+") as lifetime:
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lifetime.fileno(), fcntl.LOCK_UN)

    def test_tentative_registration_is_not_signaled_on_control_loss(self) -> None:
        process = self.launch("tentative-control-loss")
        victim_pid = _read_pid(self.directory / "victim.pid")
        self.victim_pids.append(victim_pid)
        _wait_for(self.directory / "tentative")

        self.assert_exit(process, EOF_EXIT)
        self.assertTrue(_is_alive(victim_pid))

    def test_pidfd_group_survives_reaped_leader_to_kill_descendant(self) -> None:
        # The guard must reset an inherited SIGCHLD=SIG_IGN/SA_NOCLDWAIT-like
        # disposition in itself, and the spawned daemon must receive SIG_DFL.
        # This narrows the post-spawn bind race; it is not an absence witness,
        # so any exact pidfd-bind failure must still poison the generation.
        process = self.launch(
            "registered-leader-exit-descendant",
            ignore_sigchld=True,
        )
        descendant_pid = _read_pid(self.directory / "descendant.pid")
        self.descendant_pids.append(descendant_pid)
        _wait_for(self.directory / "leader-reaped")

        self.assert_exit(process, HELPER_EXIT)
        _wait_gone(descendant_pid)

    def test_nonleader_pid_cannot_be_bound_as_a_process_group(self) -> None:
        process = self.launch("register-nonleader")

        self.assert_exit(process, 0)
        self.assertEqual(
            f"ERROR {errno.ESRCH}",
            (self.directory / "response").read_text(),
        )


def load_tests(
    loader: unittest.TestLoader,
    tests: unittest.TestSuite,
    pattern: str | None,
) -> unittest.TestSuite:
    del tests, pattern
    suite = loader.loadTestsFromTestCase(FocusedProcessGuardPidfdTest)
    discovered = suite.countTestCases()
    if discovered != 7:
        raise AssertionError(
            f"focused pidfd target must discover exactly 7 cases, got {discovered}",
        )
    return suite


if __name__ == "__main__":
    unittest.main()
