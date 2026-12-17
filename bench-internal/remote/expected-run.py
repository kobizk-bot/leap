"""expected-run.py JOB: the expected run time in seconds of submitted job JOB (a remote-run job directory): the median
of the last three ended runs of the same script (the first argument naming a .sh or .py file, by its base name; else
the whole command), each from its lease (its submission plus its "waited N s" for a VM) to its end; empty for a script
that never ran. lib.sh's lease orders the waiting jobs of a role by it."""
import re
import sys
from pathlib import Path



def script(argv):
    args = argv.split(b'\0')
    return next((Path(a.decode(errors='replace')).name for a in args if a.endswith((b'.sh', b'.py'))), argv)


job = Path(sys.argv[1])
key = script((job / 'argv').read_bytes())
runs = []
for d in job.parent.iterdir():
    try:
        if d == job or script((d / 'argv').read_bytes()) != key:
            continue
        submitted = float((d / 'submitted').read_text().split()[0])
        ended = float((d / 'ended').read_text().split()[0])
        err = (d / 'err').read_text(errors='replace')
    except (FileNotFoundError, NotADirectoryError, ValueError, IndexError):
        continue
    if not re.search(r'^remote: (bx_\w+|host-\d) \(', err, re.M):
        continue
    waited = re.search(r'^remote: waited (\d+) s for an? [\w-]+ VM$', err, re.M)
    runs.append((submitted, ended - submitted - (int(waited.group(1)) if waited else 0)))
runs.sort()
last = sorted(r for _, r in runs[-3:])
print(round(last[len(last) // 2]) if last else '')
