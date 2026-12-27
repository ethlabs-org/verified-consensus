#!/usr/bin/env python3
"""Exercise optional build restoration without network access or a Lean build."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import unittest


SCRIPTS = Path(__file__).resolve().parent


class RestoreTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="restore-build-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / "scripts").mkdir()
        shutil.copy2(SCRIPTS / "restore-build.sh", self.root / "scripts")
        shutil.copy2(SCRIPTS / "repos.toml", self.root / "scripts")
        self.bin = self.root / "bin"
        self.bin.mkdir()
        # A deliberately closed PATH makes missing-tool tests independent of the host.
        for tool in ("bash", "dirname", "python3", "grep", "mkdir", "mktemp", "rm", "mv", "tar", "cat", "sed", "find", "sleep", "timeout"):
            (self.bin / tool).symlink_to(shutil.which(tool))
        self.env = {**os.environ, "PATH": str(self.bin), "CALLS": str(self.root / "calls")}
        self.stub("git", 'if [ "$1" = rev-parse ]; then echo fixture-head; else exit 1; fi')
        self.stub("gh", '''echo "gh $*" >>"$CALLS"
case "$*" in
  'auth status') exit 0 ;;
  *'/compare/'*) echo ahead ;;
  *'/artifacts'*) [ "${ARTIFACT:-0}" = 1 ] && echo lake-build; exit 0 ;;
  *'workflows/ci.yml/runs?'*) echo '42 fixture-base' ;;
  'run download '*)
    [ "${DOWNLOAD_FAIL:-0}" = 0 ] || exit 1
    while [ "$1" != -D ]; do shift; done
    shift; mkdir -p "$1/build/lib/lean/ConsensusLean"; echo restored >"$1/build/marker"
    : >"$1/build/lib/lean/ConsensusLean/Init.olean"
    tar -C "$1" -cf "$1/lake-build.tar.zst" build
    rm -rf "$1/build" ;;
esac''')
        self.stub("zstd", '[ "${UNPACK_FAIL:-0}" = 0 ] || exit 1; cat "$2"')
        self.stub("lake", 'echo "lake $*" >>"$CALLS"; exit 0')

    def stub(self, name, body):
        p = self.bin / name
        p.write_text("#!/bin/sh\n" + body + "\n")
        p.chmod(0o755)

    def run_restore(self, **env):
        return subprocess.run([str(self.bin / "bash"), "scripts/restore-build.sh", "--force"],
                              cwd=self.root, env={**self.env, **env}, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def setup_tail(self, **env):
        # Retain setup's real optional wrapper and restore/build sequence; omit installers.
        setup = SCRIPTS.parent.joinpath(".agents/setup").read_text()
        optional = next(line for line in setup.splitlines() if line.startswith("optional()"))
        tail = setup[setup.index('step "Project build from CI (optional)"'):]
        program = "set -euo pipefail\nstep() { :; }; timed() { \"$@\"; }\n" + optional + "\n" + tail
        self.stub("install_lakeprof", "exit 0")
        return subprocess.run([str(self.bin / "bash"), "-c", program], cwd=self.root,
                              env={**self.env, **env}, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def shorten_timeouts(self):  # the real timeout, with its times cut
        real = shutil.which("timeout")
        (self.bin / "timeout").unlink()
        self.stub("timeout", f'''k=; case "$1" in --kill-after=*) k=--kill-after=0.2s; shift ;; esac
shift; exec {real} $k 0.2s "$@"''')

    def test_missing_tools_fail_clearly(self):
        for tool in ("gh", "zstd"):
            with self.subTest(tool=tool):
                p = self.bin / tool
                saved = p.read_text()
                p.unlink()
                result = self.run_restore()
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"required tool {tool} not installed", result.stdout)
                self.stub(tool, saved.split("\n", 1)[1])

    def test_missing_artifact_skips_the_full_build(self):
        result = self.setup_tail()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("no lake-build artifact", result.stdout)
        calls = (self.root / "calls").read_text()
        self.assertIn("--paginate", calls)
        self.assertIn("per_page=100", calls)
        self.assertIn("SKIPPED the project build", result.stdout)
        self.assertNotIn("lake build\n", calls)
        self.assertFalse((self.root / ".lake/build").exists())

    def test_setup_continues_after_restore_failure(self):
        (self.bin / "gh").unlink()
        result = self.setup_tail()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("required tool gh not installed", result.stdout)
        self.assertIn("setup continues without it", result.stdout)
        self.assertIn("SKIPPED the project build", result.stdout)
        self.assertFalse((self.root / "calls").exists())

    def test_setup_without_login_builds_only_on_an_existing_build(self):
        self.stub("gh", "exit 1")
        result = self.setup_tail()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("gh is not authenticated", result.stdout)
        self.assertIn("SKIPPED the project build", result.stdout)
        self.assertFalse((self.root / "calls").exists())
        modules = self.root / ".lake/build/lib/lean/ConsensusLean"
        modules.mkdir(parents=True)  # directories of an interrupted build, no module
        self.assertIn("SKIPPED the project build", self.setup_tail().stdout)
        self.assertFalse((self.root / "calls").exists())
        (modules / "Init.olean").touch()  # a partial build
        result = self.setup_tail()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("SKIPPED", result.stdout)
        self.assertIn("lake build\n", (self.root / "calls").read_text())

    def test_restore_uses_the_credential_of_git_for_gh_calls_only(self):
        gh = (self.bin / "gh").read_text().split("\n", 1)[1]
        self.stub("gh", '[ "${GH_TOKEN:-} $GH_HOST" = "secret-token github.com" ] || exit 1\n' + gh)
        self.stub("lake", """n=0; case "$(export -p)" in *secret-token*) n=1 ;; esac
echo "lake $* leaked=$n" >>"$CALLS"; exit 0""")
        self.stub("git", """case "$1 $2" in
  'rev-parse HEAD') echo fixture-head ;;
  'remote get-url') echo "$ORIGIN" ;;
  'credential fill') cat >>"$CALLS.asked"; cat "$CALLS.answer" ;;
  *) exit 1 ;;
esac""")
        answer = self.root / "calls.answer"  # a file, so that only the script itself can put the token in an environment
        github = {"ARTIFACT": "1", "ORIGIN": "https://github.com/o/r.git", "GH_TOKEN": "", "GH_HOST": "example.org", "token": "x"}
        for reply, origin in (("", github["ORIGIN"]), ("password=wrong\n", github["ORIGIN"]),
                              ("password=secret-token\n", "https://github.com.example.org/o/r"),
                              ("password=secret-token\n", "https://github.com/o/r\nhost=example.org")):
            answer.write_text(reply)
            result = self.setup_tail(**{**github, "ORIGIN": origin})
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("SKIPPED the project build", result.stdout)
        self.assertEqual((self.root / "calls.asked").read_text(), 2 * f"url={github['ORIGIN']}\n\n")
        for _ in range(2):  # the second time with a build in place, where the script itself calls lake
            result = self.setup_tail(**github)
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("secret-token", result.stdout)
        self.assertEqual((self.root / ".lake/build/marker").read_text(), "restored\n")
        calls = (self.root / "calls").read_text()
        self.assertIn("lake build --no-build ConsensusLean leaked=0\n", calls)
        self.assertNotIn("leaked=1", calls)

    def test_stalled_credential_helper_is_stopped(self):
        self.shorten_timeouts()
        self.stub("gh", "exit 1")
        self.stub("git", """case "$1 $2" in
  'rev-parse HEAD') echo fixture-head ;;
  'remote get-url') echo https://github.com/o/r ;;
  *) trap '' TERM; i=0; while [ $i -lt 50 ]; do sleep 0.1; i=$((i+1)); done ;;
esac""")
        started = time.monotonic()
        result = self.setup_tail()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("SKIPPED the project build", result.stdout)
        self.assertLess(time.monotonic() - started, 4)

    def test_failed_or_stopped_build_does_not_fail_setup(self):
        self.stub("lake", "exit 1")
        result = self.setup_tail(ARTIFACT="1")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("lake build failed or took over 10 minutes", result.stdout)
        # The build is stopped even if it ignores the first signal.
        self.shorten_timeouts()
        self.stub("lake", """[ "$*" = build ] || exit 1; trap '' TERM; i=0
while [ $i -lt 50 ]; do sleep 0.1; i=$((i+1)); done""")
        started = time.monotonic()
        result = self.setup_tail(ARTIFACT="1")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("lake build failed or took over 10 minutes", result.stdout)
        self.assertLess(time.monotonic() - started, 4)

    def test_setup_builds_on_a_restored_build(self):
        result = self.setup_tail(ARTIFACT="1")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("SKIPPED", result.stdout)
        self.assertEqual((self.root / ".lake/build/marker").read_text(), "restored\n")
        self.assertIn("lake build\n", (self.root / "calls").read_text())

    def test_failed_restore_preserves_previous_build_and_control_replaces_it(self):
        build = self.root / ".lake/build"
        build.mkdir(parents=True)
        (build / "marker").write_text("previous\n")
        for failure in ("DOWNLOAD_FAIL", "UNPACK_FAIL"):
            result = self.run_restore(ARTIFACT="1", **{failure: "1"})
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertEqual((build / "marker").read_text(), "previous\n")
            self.assertEqual(list(build.parent.glob("restore-build.*")), [])
        result = self.run_restore(ARTIFACT="1")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual((build / "marker").read_text(), "restored\n")
        self.assertEqual(list(build.parent.glob("restore-build.*")), [])


if __name__ == "__main__":
    unittest.main()
