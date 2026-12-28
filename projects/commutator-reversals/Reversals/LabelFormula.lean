import Reversals.Beads

/-! # Direct formula indexed by assignments of labelled cycles

This is an identity for the actual commutator count. It does not take a
character table, a collection of rim moves or a table of counts as input. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Beads

open Finset Equiv Alt Young Cycles Named
open scoped Classical
variable {n : ℕ} {g : G n}

def contribution (v : Vec (n+1)) (x : CycleType n) (σ : G (n+1)) :=
  if FitsBeads v x σ then (hookProduct x:ℝ)*eps σ else 0

theorem resolves (v : Vec (n+1)) (hv : ∑ i, v i = n) :
    ∑ x : CycleType n, ∑ σ : G (n+1), contribution v x σ = quotient (base v) := by
  by_cases hi : Function.Injective (base v)
  · obtain ⟨x,σ,h⟩ := sort_beads v hv hi
    rw [sum_eq_single x]
    · rw [sum_eq_single σ]
      · exact (if_pos h).trans (quotient_value h).symm
      · intro τ _ hne
        exact if_neg (fun he => hne (bead_unique he h).2)
      · simp
    · intro y _ hne
      exact sum_eq_zero fun τ _ => if_neg (fun he => hne (bead_unique he h).1)
    · simp
  · rw [collision hi]
    refine sum_eq_zero fun x _ => sum_eq_zero fun σ _ => if_neg ?_
    intro h
    have hp : StrictAnti (base v ∘ σ) := h.symm ▸ base_strict (vector_anti x)
    apply hi
    intro i j
    obtain ⟨k,rfl⟩ := σ.surjective i
    obtain ⟨l,rfl⟩ := σ.surjective j
    exact fun e => congrArg σ (hp.injective e)

theorem move_target (x : CycleType n) (σ : G (n+1)) (u : Paint g n) :
    target (vector x) σ (weights g u) ↔ FitsBeads (weights g (σ ∘ u)) x σ := by
  rw [target_base,FitsBeads,funext_iff]
  simp only [Function.comp_apply,base,weights,σ.injective.eq_iff]

theorem weighted_character (g : G n) (x : CycleType n) :
    (hookProduct x:ℝ) * irrep x g =
      ∑ u : Paint g n, ∑ σ : G (n+1), contribution (weights g u) x σ := by
  rw [irrep,chi_apply,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro σ _
  rw [eta_slot,mul_sum,mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Slots g)) σ) _ _ ?_
  intro u
  change (hookProduct x:ℝ) * (eps σ *
    (if target (vector x) σ (weights g u) then 1 else 0)) =
      contribution (weights g (σ ∘ u)) x σ
  simp only [move_target,contribution,mul_ite,mul_one,mul_zero]

theorem commutator (g : G n) :
    (F g : ℝ) = ∑ u : Paint g n, quotient (base (weights g u)) := by
  rw [hook_expansion]
  simp_rw [weighted_character]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => resolves _ (weights_sum g u)

variable {I : Type} [Fintype I]

def beads (n : ℕ) (len : I → ℕ) (u : I → Fin (n+1)) : Vec (n+1) :=
  base (fun i => ∑ c, if u c = i then len c else 0)

def labelled (n : ℕ) (len : I → ℕ) :=
  ∑ u : I → Fin (n+1), quotient (beads n len u)

/-- Reindex by any given list of labels, retaining cycles of equal length
as distinct objects. -/
theorem relabel (a : I → ℕ) (e : Slots g ≃ I) (h : ∀ c, len g c = a (e c)) :
    (F g : ℝ) = labelled n a := by
  rw [commutator,labelled]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin (n+1)))) _ _ ?_
  intro u
  congr 1
  unfold beads
  apply congrArg base
  funext i
  refine Fintype.sum_equiv e _ _ ?_
  intro c
  change (if u c = i then len g c else 0) = if u (e.symm (e c)) = i then a (e c) else 0
  rw [Equiv.symm_apply_apply,h]

theorem matching (a : I → ℕ) (h : ∀ j, Fintype.card {i : I // a i = j} = m (shape g) j) :
    ∃ e : Slots g ≃ I, ∀ c, len g c = a (e c) := by
  let f (j : ℕ) : {c : Slots g // len g c = j} ≃ {i : I // a i = j} :=
    Fintype.equivOfCardEq ((Cycles.count g j).trans (h j).symm)
  let e := (Equiv.sigmaFiberEquiv (len g)).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv a))
  refine ⟨e,?_⟩
  intro c
  exact (f (len g c) ⟨c,rfl⟩).property.symm

def lengths (t : Triple) : Fin 3 → ℕ := ![t.i,t.j,t.l]

theorem three_slots {t : Triple} (ht : Scan.Admissible n 0 2 t) (j : ℕ) :
    Fintype.card {i : Fin 3 // lengths t i = j} = m (Scan.partition ht) j := by
  rw [Scan.multiplicity,Fintype.card_subtype]
  have he : (∑ i : Fin 3, if lengths t i = j then 1 else 0 : ℕ) =
      #{i : Fin 3 | lengths t i = j} := by rw [sum_boole,Nat.cast_id]
  rw [← he]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [lengths]
  split_ifs <;> omega

/-- Closed sum over three labelled slots for the score of a legal type. -/
theorem triple {t : Triple} (ht : Scan.Admissible n 0 2 t) :
    (Scan.score n t : ℝ) = labelled n (lengths t) := by
  obtain ⟨e,he⟩ := matching (g:=representative (Scan.partition ht)) (lengths t)
    (fun j => by rw [shape_representative]; exact three_slots ht j)
  rw [Scan.score,dif_pos ht]
  exact relabel _ e he

end Reversals.Beads
end
