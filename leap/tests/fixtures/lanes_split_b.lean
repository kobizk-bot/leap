module

public section

theorem checkpointFixtureDup : 2 + 2 = 4 := rfl

theorem checkpointFixtureUsesDup : 2 + 2 = 4 := checkpointFixtureDup

/-! Two lanes build this module and `CompPoly.Data.Bytes.Bias` at once: with `LEAP_TEST_LANE_BARRIER` set, each marks
its start in that directory and waits for the other's, so that one lane cannot build both. -/
#eval show IO Unit from do
  if let some dir ← IO.getEnv "LEAP_TEST_LANE_BARRIER" then
    IO.FS.writeFile (System.FilePath.mk dir / "b") ""
    repeat
      if (← (System.FilePath.mk dir / "a").pathExists) then break
      IO.sleep 50
    -- With `LEAP_TEST_LANE_EXIT` set, lane 0 ends here for good.
    if (← IO.getEnv "LEAP_TEST_LANE_EXIT").isSome && ((← IO.getEnv "LEAP_BUILD_STRIPE").getD "").startsWith "0/" then
      IO.Process.exit 3
