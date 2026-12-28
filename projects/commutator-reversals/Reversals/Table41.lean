import Reversals.Table

/-! # Exact verification of the 17 entries in degree 41 -/

namespace Reversals.Examples
open Scan
set_option maxHeartbeats 50000000
set_option maxRecDepth 6000
set_option Elab.async false

private theorem row41_0 : Checked 41 rows41[0] := by decide +kernel
private theorem row41_1 : Checked 41 rows41[1] := by decide +kernel
private theorem row41_2 : Checked 41 rows41[2] := by decide +kernel
private theorem row41_3 : Checked 41 rows41[3] := by decide +kernel
private theorem row41_4 : Checked 41 rows41[4] := by decide +kernel
private theorem row41_5 : Checked 41 rows41[5] := by decide +kernel
private theorem row41_6 : Checked 41 rows41[6] := by decide +kernel
private theorem row41_7 : Checked 41 rows41[7] := by decide +kernel
private theorem row41_8 : Checked 41 rows41[8] := by decide +kernel
private theorem row41_9 : Checked 41 rows41[9] := by decide +kernel
private theorem row41_10 : Checked 41 rows41[10] := by decide +kernel
private theorem row41_11 : Checked 41 rows41[11] := by decide +kernel
private theorem row41_12 : Checked 41 rows41[12] := by decide +kernel
private theorem row41_13 : Checked 41 rows41[13] := by decide +kernel
private theorem row41_14 : Checked 41 rows41[14] := by decide +kernel
private theorem row41_15 : Checked 41 rows41[15] := by decide +kernel
private theorem row41_16 : Checked 41 rows41[16] := by decide +kernel

theorem verified41 : Evaluated rows41 41 := by
  apply certify
  intro i hi
  have h : i < 17 := hi
  interval_cases i
  · exact row41_0
  · exact row41_1
  · exact row41_2
  · exact row41_3
  · exact row41_4
  · exact row41_5
  · exact row41_6
  · exact row41_7
  · exact row41_8
  · exact row41_9
  · exact row41_10
  · exact row41_11
  · exact row41_12
  · exact row41_13
  · exact row41_14
  · exact row41_15
  · exact row41_16

theorem actual41 : Spaced (score 41) 41 1 T41 10 := transfer41 verified41

end Reversals.Examples
