"""vm_resume (lib.sh) against a fake Boat: a resume that comes back, one whose restore stalls a while, and one that
reports `idle` but never restores its disk, which must count as hung, stop the VM and fail."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

LIB = Path(__file__).resolve().parent / 'lib.sh'

HARNESS = r'''
set -u
source "$LIB"
R=$STATE
say() { echo "say: $*" >> "$STATE/log"; }
lease_log() { echo "lease_log $*" >> "$STATE/log"; }
sleep() { SECONDS=$((SECONDS + 20)); }
# The scenario's states, one per `bo info`, its last one repeated: STATE HYDRATED HYDRATION-JSON.
bo() {
  case $1 in
    info)
      n=$(cat "$STATE/n" 2> /dev/null || echo 0); echo $((n + 1)) > "$STATE/n"
      total=$(wc -l < "$STATE/scenario"); [ "$n" -lt "$total" ] || n=$((total - 1))
      read -r state hydrated hydration < <(sed -n "$((n + 1))p" "$STATE/scenario")
      echo "{\"sandbox\": {\"state\": \"$state\", \"hydrated\": $hydrated, \"hydration\": $hydration}}" ;;
    stop) echo "stop $2" >> "$STATE/log" ;;
    *) ;;
  esac
}
vm_ssh_config() { :; }
# The disk is local once Boat reports it hydrated.
vm_ssh_for() {
  case $3 in
    stat*) [ "$(sed -n "$(cat "$STATE/n")p" "$STATE/scenario" | cut -d' ' -f2)" = true ] && echo ext2/ext3 || echo fuse ;;
    *g=/home/agent/code/leap/.git*) echo 0 ;;
    *) return 0 ;;
  esac
}
SECONDS=0
vm_resume bx_test; echo "exit $?" >> "$STATE/log"
'''


class VmResume(unittest.TestCase):
    def resume(self, scenario):
        with tempfile.TemporaryDirectory() as tmp:
            state = Path(tmp)
            (state / 'scenario').write_text(''.join(f'{s} {h} {json.dumps(d)}\n' for s, h, d in scenario))
            subprocess.run(['bash', '-c', HARNESS], env=dict(os.environ, LIB=str(LIB), STATE=tmp,
                           REMOTE_STATE=tmp), check=True, timeout=120)
            return (state / 'log').read_text()

    def test_a_resume_that_restores_comes_back(self):
        log = self.resume([('starting', 'false', None)] * 3 +
                          [('idle', 'false', {'phase': 'fetch', 'entriesDone': n, 'percent': n}) for n in range(5)] +
                          [('idle', 'true', None)])
        self.assertIn('exit 0', log)
        self.assertNotIn('stop bx_test', log)

    def test_a_restore_stalled_under_thirty_minutes_is_waited_out(self):
        stalled = ('idle', 'false', {'phase': 'sysdelta', 'entriesDone': 7, 'percent': 40})
        log = self.resume([stalled] * 75 + [('idle', 'true', None)])  # 25 minutes at 20 s a check
        self.assertIn('exit 0', log)
        self.assertNotIn('stop bx_test', log)

    def test_idle_without_a_restore_hangs_stops_the_vm_and_fails(self):
        log = self.resume([('idle', 'false', None)])
        self.assertIn('hangs while resuming: idle for 10 minutes', log)
        self.assertIn('stop bx_test', log)
        self.assertIn('exit 1', log)

    def test_a_restore_that_never_moves_hangs_after_thirty_minutes(self):
        log = self.resume([('idle', 'false', {'phase': 'folding', 'entriesDone': 0, 'percent': 0})])
        self.assertIn('hangs while resuming: idle for 30 minutes', log)
        self.assertIn('stop bx_test', log)
        self.assertIn('exit 1', log)


if __name__ == '__main__':
    unittest.main()
