import Reversals.FiniteScan

/-! # Recovering the strict exit threshold from three groups of scores -/

namespace Reversals.Scan
open Finset Examples
variable {n s q : ℕ} {t : Triple} {F : Triple → ℕ}

open Classical in
/-- The supremum in natural numbers is zero for an empty group. -/
noncomputable def limitOf (n s : ℕ) (P : Triple → Prop) :=
  ((candidates n s 2).toFinset.filter P).sup Triple.i

theorem above (P : Triple → Prop) (hq : 2 ≤ q) :
    q ≤ limitOf n s P ↔ ∃ u, Admissible n s q u ∧ P u := by
  classical
  have e : q ≤ limitOf n s P ↔ q-1 < limitOf n s P := by omega
  rw [e,limitOf,Finset.lt_sup_iff]
  simp only [mem_filter,List.mem_toFinset,candidates_exact]
  refine exists_congr fun u => ?_
  unfold Admissible
  constructor
  · rintro ⟨⟨hu,hp⟩,hw⟩
    exact ⟨by omega,hp⟩
  · rintro ⟨hu,hp⟩
    exact ⟨⟨by omega,hp⟩,by omega⟩

theorem test_rule (hq : 2 ≤ q) (p e r : Triple → Prop)
    (he : ∀ u, r u ↔ ¬ p u ∧ ¬ e u) :
    ((∃ u, Admissible n s q u ∧ p u) ∧
       (∀ u, Admissible n s (q+1) u → r u)) ↔
      q=limitOf n s p ∧ limitOf n s e ≤ q := by
  have hs : (∀ u, Admissible n s (q+1) u → r u) ↔
      (¬∃ u, Admissible n s (q+1) u ∧ p u) ∧
      (¬∃ u, Admissible n s (q+1) u ∧ e u) := by
    constructor
    · intro h
      exact ⟨fun ⟨u,hu,hp⟩ => ((he u).mp (h _ hu)).1 hp,
        fun ⟨u,hu,hp⟩ => ((he u).mp (h _ hu)).2 hp⟩
    · rintro ⟨h1,h2⟩ u hu
      exact (he u).mpr ⟨fun hp => h1 ⟨u,hu,hp⟩, fun hp => h2 ⟨u,hu,hp⟩⟩
  rw [hs,← above p hq,← above p (by omega : 2 ≤ q+1),← above e (by omega : 2 ≤ q+1)]
  omega

theorem lower_rule (hq : 2 ≤ q) :
    Lower F n s t q ↔ q=limitOf n s (fun u => F u < F t) ∧
      limitOf n s (fun u => F u = F t) ≤ q :=
  test_rule hq _ _ _ (fun u => by dsimp; omega)

theorem upper_rule (hq : 2 ≤ q) :
    Upper F n s t q ↔ q=limitOf n s (fun u => F t < F u) ∧
      limitOf n s (fun u => F u = F t) ≤ q :=
  test_rule hq _ _ _ (fun u => by dsimp; omega)

end Reversals.Scan
