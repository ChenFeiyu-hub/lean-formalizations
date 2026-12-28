import Reversals.Experiment
import Reversals.StopRule

/-! # When labels and the entire lower-threshold experiment coincide

No assumption on a supplied list of successful targets is made. We use
the values of the minima and a separation inequality for the other
parities. They are the inputs from the asymptotic analysis in Section 2.
-/

noncomputable section
namespace Reversals.Crossings
open Finset Scan Experiment Examples

variable {n : ℕ} {t : Triple} {q i d k : ℕ}

/-- Comparisons sufficient for the reduction. The last disjunction says
either every later competitor is at least as large, or a competitor at
the last feasible threshold is at most as large. Equalities are allowed.
No assertion about the minimizer at threshold 2 is needed. -/
structure Bounds (n : ℕ) : Prop where
  odd : n%2 = 1
  bottom : ∀ a, 3 ≤ a → evenCeil a ≤ n/3 →
    Minimizes (score n) n 0 a (repeated n (evenCeil a))
  separate : ∀ t, Admissible n 0 2 t → t.j+3 ≤ n/3 →
    (t.i%2 ≠ 0 ∨ t.j%2 ≠ 1) →
    (∀ u, Admissible n 0 (t.j+1) u → score n t ≤ score n u) ∨
    ∃ u, Admissible n 0 (n/3) u ∧ score n u ≤ score n t

open Classical in
/-- The full experiment over sorted targets and all legal competitors. -/
def targets (n : ℕ) : Finset Triple :=
  ((candidates n 0 2).toFinset).filter (fun t => ∃ q, Ordinary (score n) n t q)

theorem mem {n : ℕ} {t : Triple} :
    t ∈ targets n ↔ Admissible n 0 2 t ∧ ∃ q, Ordinary (score n) n t q := by
  classical
  simp only [targets,mem_filter,List.mem_toFinset,candidates_exact]

theorem parity (h : Bounds n) (ht : Admissible n 0 2 t)
    (hq : Ordinary (score n) n t q) : t.i%2 = 0 ∧ t.j%2 = 1 := by
  obtain ⟨ha,hb,⟨u,hu,hlt⟩,hw⟩ := hq
  by_contra he
  rcases h.separate t ht (by omega) (by omega) with lo|⟨v,hv,hh⟩
  · exact not_le_of_gt hlt (lo u (nested hu ha))
  exact not_le_of_gt (hw v (nested hv (by omega))) hh

theorem exit_iff (h : Bounds n) (ht : Admissible n 0 2 t) (hj : t.j%2 = 1) (q : ℕ) :
    Ordinary (score n) n t q ↔ ∃ k, q = t.j+1+2*k ∧ Hit (score n) n t k := by
  apply ordinary_iff_hit h.odd hj
  intro a ha he
  exact h.bottom a (by unfold Admissible at ht; omega) he

def project (n : ℕ) (a : Label) : Triple := target n a.1 a.2.1

theorem threshold (h : Bounds n) (ha : (i,d,k) ∈ hits n) :
    Ordinary (score n) n (target n i d) (i+d+1+2*k) := by
  have hs := (exact_indices _ _ _ _).mp ha
  have ht := (legal hs).1
  obtain ⟨_,hi,_,hd,hk⟩ := hs
  exact (exit_iff h ht (by simp only [target]; omega) _).mpr ⟨k,rfl,hk⟩

theorem into (h : Bounds n) (a : Label) (ha : a ∈ hits n) : project n a ∈ targets n := by
  rcases a with ⟨i,d,k⟩
  exact mem.mpr ⟨(legal ((exact_indices _ _ _ _).mp ha)).1, _, threshold h ha⟩

theorem onto (h : Bounds n) (t : Triple) (ht : t ∈ targets n) :
    ∃ a ∈ hits n, project n a = t := by
  obtain ⟨hu,q,hq⟩ := mem.mp ht
  have ⟨hi,hj⟩ := parity h hu hq
  obtain ⟨k,_,hk⟩ := (exit_iff h hu hj q).mp hq
  have hd := first_gap hi hj (by unfold Admissible at hu; omega)
  obtain ⟨d,he,hd,ho⟩ := hd
  have eq : target n t.i d = t := by
    rcases t with ⟨a,b,c⟩
    simp only [Admissible] at hu
    simp only [target,Triple.mk.injEq,true_and] at he ⊢
    omega
  refine ⟨(t.i,d,k),(exact_indices _ _ _ _).mpr ⟨hu.1,hi,hd,ho,?_⟩,eq⟩
  rwa [eq]

theorem unique (h : Bounds n) : Set.InjOn (project n) ↑(hits n) := by
  rintro ⟨i,d,k⟩ ha ⟨i',d',k'⟩ hb he
  simp only [project,target,Triple.mk.injEq] at he
  have ei : i = i' := he.1
  have ed : d = d' := by omega
  subst i' d'
  have hh := one_direction (fun _ _ => Nat.lt_asymm)
    (threshold h ha).2.2 (threshold h hb).2.2
  have ek : k = k' := by omega
  rw [ek]

/-- The number of labels counts the targets, without multiplicity. -/
theorem counts (h : Bounds n) : count n = (targets n).card := by
  apply card_bij (fun a _ => project n a)
  · exact into h
  · exact fun _ ha _ hb he => unique h ha hb he
  · intro t ht
    obtain ⟨a,ha,he⟩ := onto h t ht
    exact ⟨a,ha,he⟩

end Reversals.Crossings
end
