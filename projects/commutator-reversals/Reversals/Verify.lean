import Reversals.Runtime
import Reversals.Examples
import Reversals.Sparse

/-! # Meaning of the Boolean test in the runtime checker

The following equivalence is a kernel proof about every input table.
The execution of the compiled test on a particular table is a separate
computation. No runtime result is imported into a proof.
-/

namespace Reversals.Runtime
open Fast Examples
set_option maxHeartbeats 1800000

theorem memo_eq (f : ℕ → ℕ) (m : ℕ) : (memo f m).lookup = f := by
  funext i
  simp [memo]

theorem fact_eq : fact = Nat.factorial := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [fact,ih,Nat.factorial_succ]

theorem compute_eq (a b c n : ℕ) : compute a b c n = summed a b c n := by
  simp only [compute,memo_eq,fact_eq]
  rfl

theorem score (n : ℕ) (t : Triple) (ht : Scan.Admissible n 0 2 t) :
    compute t.i t.j t.l n = (Scan.score n t : ℤ) := by
  rcases t with ⟨a,b,c⟩
  have he := ht
  simp only [Scan.Admissible] at he
  rw [compute_eq,sparse_eq (n:=n) (c:=c) a b (by omega) (by omega),Fast.score_eq ht]

theorem correct (n : ℕ) (rows : Rows) : check n rows = true ↔ Evaluated rows n := by
  simp only [check,List.all_eq_true,row,Bool.and_eq_true,decide_eq_true_eq]
  unfold Evaluated
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  by_cases ht : Scan.Admissible n 0 2 p.1
  · rw [and_iff_right ht,and_iff_right ht,score _ _ ht,← Beads.triple ht]
    simp only [Nat.cast_inj]
    exact eq_comm
  simp [ht]

theorem ordinary (h : check 211 rows211 = true) :
    Scan.Ordinary (Scan.score 211) 211 T211 62 :=
  transfer211 ((correct _ _).mp h)

theorem returns (h : check 639 rows639 = true) (s q : ℕ) :
    Scan.Spaced (Scan.score 639) 639 s T639 q ↔ (s=1 ∧ q=210) ∨ (s=3 ∧ q=208) :=
  transfer639 ((correct _ _).mp h) s q

end Reversals.Runtime
