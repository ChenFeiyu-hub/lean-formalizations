import Reversals.Table

/-! # Exact verification of the 11 entries in degree 59 -/

namespace Reversals.Examples
open Scan
set_option maxHeartbeats 50000000
set_option maxRecDepth 6000
set_option Elab.async false

private theorem row59_0 : Checked 59 rows59[0] := by decide +kernel
private theorem row59_1 : Checked 59 rows59[1] := by decide +kernel
private theorem row59_2 : Checked 59 rows59[2] := by decide +kernel
private theorem row59_3 : Checked 59 rows59[3] := by decide +kernel
private theorem row59_4 : Checked 59 rows59[4] := by decide +kernel
private theorem row59_5 : Checked 59 rows59[5] := by decide +kernel
private theorem row59_6 : Checked 59 rows59[6] := by decide +kernel
private theorem row59_7 : Checked 59 rows59[7] := by decide +kernel
private theorem row59_8 : Checked 59 rows59[8] := by decide +kernel
private theorem row59_9 : Checked 59 rows59[9] := by decide +kernel
private theorem row59_10 : Checked 59 rows59[10] := by decide +kernel

theorem verified59 : Evaluated rows59 59 := by
  apply certify
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · exact row59_0
  · exact row59_1
  · exact row59_2
  · exact row59_3
  · exact row59_4
  · exact row59_5
  · exact row59_6
  · exact row59_7
  · exact row59_8
  · exact row59_9
  · exact row59_10

theorem actual59 : Upper (score 59) 59 0 T59 17 := transfer59 verified59

end Reversals.Examples
