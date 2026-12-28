import Reversals.Verify
import Reversals.Check211
import Reversals.Extremizers

/-! # The checked part of the input tables

The three entries for the direct comparison at 211 are matched against
the table itself. Its other 63 entries suffice for the assertions about
all admissible competitors.
-/

namespace Reversals.Examples
open Scan

theorem short_checks : Runtime.check 25 rows25 = true ∧
    Runtime.check 41 rows41 = true ∧ Runtime.check 59 rows59 = true :=
  ⟨(Runtime.correct _ _).mpr verified25, (Runtime.correct _ _).mpr verified41,
    (Runtime.correct _ _).mpr verified59⟩

def focus : Rows :=
  let F := reading rows211
  [(⟨62,62,87⟩,F ⟨62,62,87⟩),(T211,F T211),(⟨64,64,83⟩,F ⟨64,64,83⟩)]

def remaining := rows211.filter fun p => p ∉ focus

theorem sizes : focus.length = 3 ∧ remaining.length = 63 ∧
    ∀ p ∈ focus, p ∈ rows211 := by decide +kernel

theorem focus_correct : Evaluated focus 211 := by
  intro p hp
  have h (t : Triple) (ht : Admissible 211 0 2 t) (he : score 211 t = reading rows211 t) :
      Admissible 211 0 2 t ∧ (reading rows211 t:ℝ) = Beads.labelled 211 (Beads.lengths t) :=
    ⟨ht,by rw [← he,Beads.triple ht]⟩
  simp only [focus,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact h ⟨62,62,87⟩ (by decide) (by rw [exact211L]; decide +kernel)
  · exact h T211 (by decide) (by rw [T211,exact211T]; decide +kernel)
  · exact h ⟨64,64,83⟩ (by decide) (by rw [exact211R]; decide +kernel)

theorem complete211 (hr : Runtime.check 211 remaining = true) : Evaluated rows211 211 := by
  intro p hp
  by_cases hf : p ∈ focus
  · exact focus_correct p hf
  exact (Runtime.correct _ _).mp hr p (List.mem_filter.mpr ⟨hp,by simpa using hf⟩)

theorem ordinary211 (hr : Runtime.check 211 remaining = true) :
    Ordinary (score 211) 211 T211 62 := transfer211 (complete211 hr)

end Reversals.Examples
