import Reversals.Evaluate
import Reversals.Examples

/-! # Certifying an entire input table one row at a time -/

namespace Reversals.Examples
open Scan Fast

def Checked (n : ℕ) (p : Triple × ℕ) :=
  Admissible n 0 2 p.1 ∧ reduced p.1.i p.1.j p.1.l n = (p.2:ℤ)
instance (n : ℕ) (p : Triple × ℕ) : Decidable (Checked n p) := by
  unfold Checked
  infer_instance

theorem certify {n : ℕ} {rows : Rows} (h : ∀ i, ∀ hi : i < rows.length, Checked n rows[i]) :
    Evaluated rows n := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
  obtain ⟨ht,he⟩ := h i hi
  refine ⟨ht,?_⟩
  rw [← Beads.triple ht]
  exact congrArg Nat.cast (certificate ht he).symm

end Reversals.Examples
