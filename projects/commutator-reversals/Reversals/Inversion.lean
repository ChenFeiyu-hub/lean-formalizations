import Reversals.Sieve
import Mathlib.Data.Finset.Powerset

/-! # Truncated inclusion-exclusion on a Boolean lattice

This file proves the column estimate behind the finite inversion inequality.
All sums are finite. The universe can include incompatible labels. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Inversion
open Finset
variable {α : Type*} [DecidableEq α] {F T U S : Finset α} {h k : ℕ}

def inc (F S : Finset α) : ℝ := if F ⊆ S then 1 else 0
def delta (F T : Finset α) : ℝ := if F = T then 1 else 0
def row (k : ℕ) (F T : Finset α) : ℝ := ∑ S ∈ T.powersetCard k, inc F S
def kernel (h : ℕ) (F T : Finset α) : ℝ :=
  ∑ k ∈ range h, (-1:ℝ)^(k-F.card) * row k F T

theorem inc_nonneg (F S : Finset α) : 0 ≤ inc F S := by
  unfold inc
  split <;> norm_num

theorem delta_le_inc (F S : Finset α) : delta F S ≤ inc F S := by
  by_cases h : F = S
  · simp [inc,delta,h]
  · simpa only [delta,if_neg h] using inc_nonneg F S

theorem row_zero (hbad : ¬ F ⊆ T ∨ k < F.card) : row k F T = 0 := by
  refine sum_eq_zero ?_
  intro S hs
  obtain ⟨hst,hc⟩ := mem_powersetCard.mp hs
  refine if_neg ?_
  intro hfs
  rcases hbad with h|h
  · exact h (hfs.trans hst)
  · have := card_le_card hfs
    omega

theorem row_eq (hf : F ⊆ T) (hk : F.card ≤ k) :
    row k F T = Poisson.basis (k-F.card) (T.card-F.card) := by
  have he : row k F T =
      ∑ _ ∈ (T \ F).powersetCard (k-F.card), (1:ℝ) := by
    unfold row inc
    rw [← sum_filter]
    refine sum_bij' (fun S _ => S \ F) (fun B _ => F ∪ B) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      obtain ⟨hp,hfs⟩ := mem_filter.mp hs
      obtain ⟨hst,hc⟩ := mem_powersetCard.mp hp
      exact mem_powersetCard.mpr
        ⟨sdiff_subset_sdiff hst (Subset.refl _),by change (S \ F).card = k-F.card; rw [card_sdiff hfs,hc]⟩
    · intro B hb
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hb
      have hd : Disjoint F B := disjoint_sdiff.mono_right hsub
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset hf (hsub.trans sdiff_subset),
          by rw [card_union_of_disjoint hd,hc]; omega⟩,subset_union_left⟩
    · intro S hs
      exact union_sdiff_of_subset (mem_filter.mp hs).2
    · intro B hb
      have hs := (mem_powersetCard.mp hb).1
      ext x
      simp only [mem_sdiff,mem_union]
      have hn : x ∈ B → x ∉ F := fun hx => (mem_sdiff.mp (hs hx)).2
      tauto
    · intros; rfl
  rw [he,sum_const,card_powersetCard,card_sdiff hf,nsmul_eq_mul,mul_one]
  rfl

theorem kernel_short (hf : F ⊆ T) (hh : F.card < h) :
    kernel h F T = Poisson.partialSum (h-F.card-1) (T.card-F.card) := by
  unfold kernel Poisson.partialSum
  rw [← sum_filter_of_ne (p:=fun k : ℕ => F.card ≤ k)
    (fun k _ hk => by by_contra hlt; exact hk (by
      rw [row_zero (Or.inr (Nat.lt_of_not_ge hlt)),mul_zero]))]
  refine sum_bij' (fun k _ => k-F.card) (fun j _ => j+F.card) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter,mem_range] at hk
    change k-F.card ∈ range (h-F.card-1+1)
    rw [mem_range]
    omega
  · intro j hj
    change j+F.card ∈ (range h).filter (fun k => F.card ≤ k)
    simp only [mem_filter,mem_range] at *
    constructor <;> omega
  · intro k hk
    exact Nat.sub_add_cancel (mem_filter.mp hk).2
  · intro j _
    exact Nat.add_sub_cancel j F.card
  · intro k hk
    rw [row_eq hf (mem_filter.mp hk).2]

theorem kernel_out (hbad : ¬ F ⊆ T ∨ h ≤ F.card) : kernel h F T = 0 := by
  refine sum_eq_zero ?_
  intro k hk
  rw [row_zero (by rw [mem_range] at hk; rcases hbad with h|h
                   · exact Or.inl h
                   · exact Or.inr (hk.trans_le h)),mul_zero]

theorem short_error (hh : F.card < h) :
    |kernel h F T - delta F T| ≤ row h F T := by
  by_cases hf : F ⊆ T
  · rw [kernel_short hf hh,row_eq hf hh.le]
    by_cases he : F = T
    · subst T
      simp [delta,Poisson.basis,Nat.choose_eq_zero_of_lt (show 0 < h-F.card by omega)]
    have hlt := card_lt_card (show F ⊂ T from ⟨hf,fun ht => he (Subset.antisymm hf ht)⟩)
    have hp : 0 < h - F.card := by omega
    rw [delta,if_neg he,sub_zero,show T.card-F.card = (T.card-F.card-1)+1 by omega,
      Poisson.partial_succ,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (Poisson.basis_nonneg _ _)]
    unfold Poisson.basis
    have : h-F.card = (h-F.card-1)+1 := by omega
    conv_rhs => rw [this,Nat.choose_succ_succ',Nat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  · have he : F ≠ T := by rintro rfl; exact hf (Subset.refl _)
    rw [kernel_out (Or.inl hf),row_zero (Or.inl hf),delta,if_neg he,sub_zero,abs_zero]

/-- At rank h, charge a set S for all its proper subsets and for the input
T itself. This counts the missing large inputs exactly within the factor 2^h. -/
def charge (F T S : Finset α) := inc F S - delta F S + delta F T

theorem residual (h : ℕ) (F T : Finset α) :
    |kernel h F T - delta F T| ≤ ∑ S ∈ T.powersetCard h, charge F T S := by
  by_cases hh : F.card < h
  · refine (short_error hh).trans (sum_le_sum ?_)
    intro S hs
    have hc := (mem_powersetCard.mp hs).2
    have ne : F ≠ S := by rintro rfl; omega
    simp only [charge,delta,if_neg ne,sub_zero]
    split <;> linarith
  rw [kernel_out (Or.inr (Nat.le_of_not_gt hh)),zero_sub,abs_neg]
  calc
    _ ≤ ∑ _ ∈ T.powersetCard h, delta F T := by
      by_cases he : F = T
      · subst T
        simp only [delta,↓reduceIte,abs_one,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]
        exact_mod_cast (show 1 ≤ F.card.choose h from Nat.choose_pos (Nat.le_of_not_gt hh))
      · simp [delta,he]
    _ ≤ _ := sum_le_sum fun S _ => le_add_of_nonneg_left (sub_nonneg.mpr (delta_le_inc F S))

theorem sum_delta (ht : T ⊆ U) : ∑ F ∈ U.powerset, delta F T = 1 := by
  simp [delta,ht]

theorem sum_inc (hs : S ⊆ U) : ∑ F ∈ U.powerset, inc F S = (2:ℝ)^S.card := by
  have he : U.powerset.filter (fun F => F ⊆ S) = S.powerset := by
    ext F
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.trans hs,h⟩⟩
  simp only [inc,sum_boole,he,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

theorem column (ht : T ⊆ U) (h : ℕ) :
    ∑ F ∈ U.powerset, |kernel h F T - delta F T| ≤
      ∑ _ ∈ T.powersetCard h, (2:ℝ)^h := by
  refine (sum_le_sum fun F _ => residual h F T).trans ?_
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl ?_)
  intro S hs
  obtain ⟨hst,hc⟩ := mem_powersetCard.mp hs
  simp only [charge,sum_add_distrib,sum_sub_distrib,sum_inc (hst.trans ht),
    sum_delta ht,sum_delta (hst.trans ht),hc]
  ring

end Reversals.Inversion
end
