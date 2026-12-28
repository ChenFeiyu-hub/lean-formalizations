import Reversals.Model
import Mathlib.Data.Fin.Tuple.Sort

/-! # Sorting the shifted beads in the alternant

For an assignment of labelled cycles, move bead i by the total length
assigned to i. Collisions contribute zero. Otherwise there is a unique
sorted partition and the Vandermonde quotient carries the sorting sign. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Beads

open Finset Equiv Alt Young Cycles ShapesData.Shapes
open scoped Classical
variable {n d : ℕ}

theorem realize_rows (a : Vec d) (ha : Antitone a) (cap : ℕ) (hc : ∀ i, a i ≤ cap) :
    ∃ l : Shape, Fits (∑ i, a i) cap l ∧ ∀ i, entry l i.val = a i := by
  induction d generalizing cap with
  | zero =>
    exact ⟨[],by simpa using (Fits.nil (cap:=cap)),fun i => Fin.elim0 i⟩
  | succ d ih =>
    by_cases hz : a 0 = 0
    · have h0 (i : Fin (d+1)) : a i = 0 := Nat.eq_zero_of_le_zero ((ha (Fin.zero_le i)).trans_eq hz)
      refine ⟨[],?_,?_⟩
      · simp only [h0,sum_const_zero]
        exact Fits.nil
      · intro i
        rw [h0]
        exact entry_out (by simp)
    · let u : Vec d := fun i => a i.succ
      obtain ⟨l,hl,he⟩ := ih u (fun _ _ h => ha (Fin.succ_le_succ_iff.mpr h))
        (a 0) (fun i => ha (Fin.zero_le _))
      refine ⟨a 0 :: l,?_,?_⟩
      · rw [Fin.sum_univ_succ]
        exact Fits.cons (Nat.one_le_iff_ne_zero.mpr hz) (hc 0) hl
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact he i

theorem realize_vector (a : Vec (n+1)) (ha : Antitone a) (hs : ∑ i, a i = n) :
    ∃ x : CycleType n, vector x = a := by
  have hc (i) : a i ≤ n := by
    rw [← hs]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨l,hl,he⟩ := realize_rows a ha n hc
  rw [hs] at hl
  refine ⟨Young.partition hl,?_⟩
  funext i
  rw [vector,rows_partition,he]

theorem unshift {p : Vec (n+1)} (hp : StrictAnti p) :
    ∃ a, Antitone a ∧ base a = p := by
  have hg : Antitone (fun i : Fin (n+1) => p i + i.val) := by
    change Monotone (fun i : Fin (n+1) => OrderDual.toDual (p i + i.val))
    rw [Fin.monotone_iff_le_succ]
    intro i
    change p i.succ + i.succ.val ≤ p i.castSucc + i.castSucc.val
    have hi := hp i.castSucc_lt_succ
    change p i.succ + (i.val+1) ≤ p i.castSucc + i.val
    omega
  have hb (i : Fin (n+1)) : i.rev.val ≤ p i := by
    have hh : p (Fin.last n) + (Fin.last n).val ≤ p i + i.val := hg (Fin.le_last i)
    simp only [Fin.val_last,Fin.val_rev] at *
    omega
  refine ⟨fun i => p i - i.rev.val,?_,?_⟩
  · intro i j hij
    have he : p j + j.val ≤ p i + i.val := hg hij
    simp only [Fin.val_rev]
    omega
  · funext i
    exact Nat.sub_add_cancel (hb i)

def FitsBeads (v : Vec (n+1)) (x : CycleType n) (σ : G (n+1)) :=
  base v ∘ σ = base (vector x)

theorem sort_beads (v : Vec (n+1)) (hn : ∑ i, v i = n) (hi : Function.Injective (base v)) :
    ∃ (x : CycleType n) (σ : G (n+1)), FitsBeads v x σ := by
  let σ := Tuple.sort (fun i => OrderDual.toDual (base v i))
  have hm : Antitone (base v ∘ σ) := Tuple.monotone_sort (fun i => OrderDual.toDual (base v i))
  have hs : StrictAnti (base v ∘ σ) := by
    intro i j h
    exact lt_of_le_of_ne (hm h.le) (fun e => h.ne' (σ.injective (hi e)))
  obtain ⟨a,ha,he⟩ := unshift hs
  have hsum : ∑ i, a i = n := by
    have h : ∑ i, base a i = ∑ i, base v i := by
      rw [he]
      exact Equiv.sum_comp σ (base v)
    simp only [base,sum_add_distrib] at h
    exact (Nat.add_right_cancel h).trans hn
  obtain ⟨x,hx⟩ := realize_vector a ha hsum
  exact ⟨x,σ,by rw [FitsBeads,hx,he]⟩

theorem bead_unique {v : Vec (n+1)} {x y : CycleType n} {σ τ : G (n+1)}
    (h : FitsBeads v x σ) (h' : FitsBeads v y τ) : x = y ∧ σ = τ := by
  have hm : StrictAnti (base v ∘ σ) := h.symm ▸ base_strict (vector_anti x)
  have hm' : StrictAnti (base v ∘ τ) := h'.symm ▸ base_strict (vector_anti y)
  have he := Tuple.unique_antitone hm.antitone hm'.antitone
  have hi : Function.Injective (base v) := by
    intro i j
    obtain ⟨k,rfl⟩ := σ.surjective i
    obtain ⟨l,rfl⟩ := σ.surjective j
    intro hkl
    exact congrArg σ (hm.injective hkl)
  constructor
  · apply vector_inj
    funext i
    have he' : base (vector x) i = base (vector y) i := congrFun (h.symm.trans (he.trans h')) i
    exact Nat.add_right_cancel he'
  · exact Equiv.ext fun i => hi (congrFun he i)

def quotient (p : Vec d) : ℝ := facts p / vand p

theorem collision {p : Vec d} (h : ¬ Function.Injective p) : quotient p = 0 := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i,j,he,hij⟩ := h
  have hr : detMatrix p i = detMatrix p j := by
    funext k
    simp [detMatrix,he]
  rw [quotient,← det_vand,Matrix.det_zero_of_row_eq hij hr,div_zero]

theorem permute_vand (p : Vec d) (σ : G d) :
    vand (p ∘ σ) = eps σ * vand p := by
  rw [← det_vand,← det_vand]
  exact Matrix.det_permute σ (detMatrix p)

theorem quotient_value {v : Vec (n+1)} {x : CycleType n} {σ : G (n+1)}
    (h : FitsBeads v x σ) : quotient (base v) = (hookProduct x:ℝ)*eps σ := by
  have hv : 0 < vand (base (vector x)) := vand_pos (base_strict (vector_anti x))
  have he : vand (base (vector x)) = eps σ * vand (base v) := by
    rw [← h]
    exact permute_vand (base v) σ
  have hn : vand (base v) ≠ 0 := by
    intro h0
    rw [he,h0,mul_zero] at hv
    exact lt_irrefl _ hv
  have hf : facts (base (vector x)) = facts (base v) := by
    rw [← h]
    exact Equiv.prod_comp σ (fun i => ((base v i).factorial:ℝ))
  have hh : (hookProduct x:ℝ) * vand (base (vector x)) = facts (base (vector x)) :=
    hooks_vand (valid x) (le_trans (shape_height (valid x)).2 (Nat.le_succ _))
  rw [quotient,div_eq_iff hn,← hf,← hh,he,mul_assoc]

end Reversals.Beads
end
