"""unit-results.py's reading of `cargo test` output: each binary's summary, and the doctests as a binary of their own."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


def results(log):
    with tempfile.NamedTemporaryFile('w', suffix='.log') as f:
        f.write(log)
        f.flush()
        out = subprocess.run([sys.executable, '-B', str(HERE / 'unit-results.py'), 'kernel', '0', f.name],
                             capture_output=True, text=True, check=True).stdout
    return [json.loads(l) for l in out.splitlines()]


class UnitResults(unittest.TestCase):
    def test_a_binary_that_exits_before_its_summary_stays_incomplete_beside_the_doctests(self):
        rows = results('''     Running tests/cli.rs (target/release/deps/cli-1)
running 2 tests
test a ... ok
   Doc-tests leap_kernel
running 0 tests
test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
''')
        unit, cli, doctests = rows
        self.assertEqual(unit['binaries'], 2)
        self.assertEqual((cli['binary'], cli['passed'], cli['completed']), ('kernel/tests/cli.rs', 1, False))
        self.assertEqual((doctests['binary'], doctests['completed']), ('kernel/leap_kernel', True))

    def test_failures_and_compile_errors_are_counted(self):
        rows = results('''error: could not compile `leap-kernel` (lib test) due to 1 previous error
     Running unittests src/lib.rs (target/release/deps/leap_kernel-1)
test x ... FAILED
test y ... ok
test result: FAILED. 1 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.10s
''')
        self.assertEqual(rows[0]['compileErrors'], 1)
        self.assertEqual((rows[1]['failedTests'], rows[1]['passed'], rows[1]['completed']), (['x'], 1, True))


if __name__ == '__main__':
    unittest.main()
