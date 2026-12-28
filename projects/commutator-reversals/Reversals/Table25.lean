import Reversals.Table

/-! # Exact verification of the 8 entries in degree 25 -/

namespace Reversals.Examples
open Scan
set_option maxHeartbeats 50000000
set_option maxRecDepth 6000
set_option Elab.async false

private theorem row25_0 : Checked 25 rows25[0] := by decide +kernel
private theorem row25_1 : Checked 25 rows25[1] := by decide +kernel
private theorem row25_2 : Checked 25 rows25[2] := by decide +kernel
private theorem row25_3 : Checked 25 rows25[3] := by decide +kernel
private theorem row25_4 : Checked 25 rows25[4] := by decide +kernel
private theorem row25_5 : Checked 25 rows25[5] := by decide +kernel
private theorem row25_6 : Checked 25 rows25[6] := by decide +kernel
private theorem row25_7 : Checked 25 rows25[7] := by decide +kernel

theorem verified25 : Evaluated rows25 25 := by
  apply certify
  intro i hi
  have h : i < 8 := hi
  interval_cases i
  · exact row25_0
  · exact row25_1
  · exact row25_2
  · exact row25_3
  · exact row25_4
  · exact row25_5
  · exact row25_6
  · exact row25_7

end Reversals.Examples
