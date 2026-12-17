module

public import CompPoly.Data.Bytes.Bias
public import CompPoly.Data.Classes.LawfulBEq

public section

theorem checkpointFixtureCrashes : 2 + 2 = 4 := checkpointFixtureUsesDup

/-! With `LEAP_TEST_KILL_KERNEL_ONCE` set, the first build of this module kills the build's kernel process (the child
of the lanes' parent that runs `kernel-worker`) mid-build: the build starts another, and builds every module. -/
#eval show IO Unit from do
  if let some dir ← IO.getEnv "LEAP_TEST_KILL_KERNEL_ONCE" then
    let marker := System.FilePath.mk dir / "killed"
    unless (← marker.pathExists) do
      IO.FS.writeFile marker ""
      let script := "z=$(ps -o ppid= -p " ++ toString (← IO.Process.getPID) ++
        "); for p in $(pgrep -P $z); do grep -qa kernel-worker /proc/$p/cmdline && kill -KILL $p; done"
      let _ ← IO.Process.output { cmd := "sh", args := #["-c", script] }

theorem checkpointFixtureAfterKill : 2 + 2 = 4 := checkpointFixtureCrashes
