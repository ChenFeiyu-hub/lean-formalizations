import Reversals.Alternating
import Reversals.Outside

/-! # Kernel evaluation with two prefix filters -/

namespace Reversals.Fast
open Finset Alt Beads

set_option maxHeartbeats 1500000

def plane (a b c n i : ℕ) : ℤ :=
  addUp (fun j =>
    if j = i ∨ j < b ∨ j = b+i then addUp (quick a b c i j) (n+1)
    else 0) (n+1)
def reduced (a b c n : ℕ) := addUp (plane a b c n) a

variable {a b c n : ℕ}

theorem plane_eq (h : a+b+c=n) (hb : 0 < b) (i : Index n) :
    (plane a b c n i : ℝ) = lift b (lift c quotient) (move (stair n) a i) := by
  rw [plane,addUp_eq,lift]
  apply sum_congr rfl
  intro j _
  split
  · rw [after_two h]
    have he : quick a b c i j = fast a b c i j := funext (quick_eq _ _ _ _ _)
    rw [he]
  · next he => rw [second_kill hb a c he,Int.cast_zero]

theorem reduced_eq (h : a+b+c=n) (ha : 0 < a) (hb : 0 < b) :
    (reduced a b c n : ℝ) = labelled n (Beads.lengths ⟨a,b,c⟩) := by
  rw [reduced,addUp_eq,Fin.sum_univ_eq_sum_range (fun i => (plane a b c n i:ℝ))]
  have he : (∑ i ∈ range a, (plane a b c n i:ℝ)) =
       ∑ i ∈ range (n+1), (plane a b c n i:ℝ) := by
    apply sum_subset (range_mono (by omega))
    intro i hi hi'
    simp only [mem_range,not_lt] at hi hi'
    exact (plane_eq h hb ⟨i,hi⟩).trans (first_kill ha b c hi')
  rw [he,← Fin.sum_univ_eq_sum_range (fun i => (plane a b c n i:ℝ)),assign h,lift]
  exact sum_congr rfl fun i _ => plane_eq h hb i

theorem score_eq (ht : Scan.Admissible n 0 2 ⟨a,b,c⟩) :
    (Scan.score n ⟨a,b,c⟩:ℤ) = reduced a b c n := by
  have hh := ht
  simp only [Scan.Admissible] at hh
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_natCast,triple ht,reduced_eq (a:=a) (b:=b) (c:=c) ht.2.2.2.2 (by omega) (by omega)]

/-- The certificate relates a closed integer calculation to the score. -/
theorem certificate (ht : Scan.Admissible n 0 2 ⟨a,b,c⟩) {w : ℕ}
    (h : reduced a b c n = (w:ℤ)) : Scan.score n ⟨a,b,c⟩ = w :=
  Nat.cast_injective (R:=ℤ) ((score_eq ht).trans h)

end Reversals.Fast
