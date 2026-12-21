import Lean

open Lean Elab

run_cmd do
  for (input, expected, start, stop) in
      [(" \t\r\n", "", 6, 6), ("\tα β\r", "α β", 3, 8),
       ("\x0b\x0c", "\x0b\x0c", 2, 4), ("\u00a0α\u00a0", "\u00a0α\u00a0", 2, 8),
       ("", "", 2, 2), (" α ", "α", 3, 5)] do
    let original := ("π" ++ input ++ "λ").toSlice.drop 1 |>.dropEnd 1
    let trimmed := original.trimAscii
    unless trimmed.copy == expected && original.copy == input &&
        trimmed.str == original.str && trimmed.startInclusive.offset.byteIdx == start &&
        trimmed.endExclusive.offset.byteIdx == stop do
      throwError "incorrect trimmed slice for {repr input}"
