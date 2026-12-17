module

public import CompPoly.Data.Bytes.Bias
public import CompPoly.Data.Classes.LawfulBEq

public section

theorem checkpointFixtureCrashes : 2 + 2 = 4 := checkpointFixtureUsesDup

/-! With `LEAP_TEST_CRASH_ONCE` set, the first build of this module aborts its process (a lane, after it built one of
the imports), which the build replays without the module. -/
#eval show IO Unit from do
  if let some dir ← IO.getEnv "LEAP_TEST_CRASH_ONCE" then
    let marker := System.FilePath.mk dir / "crashed"
    unless (← marker.pathExists) do
      IO.FS.writeFile marker ""
      let _ ← IO.Process.spawn { cmd := "kill", args := #["-ABRT", toString (← IO.Process.getPID)] }
      IO.sleep 60000
