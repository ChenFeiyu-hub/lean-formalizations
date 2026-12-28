import Reversals.Phase

/-! # The law of the ideal arithmetic cluster

A sample u in (0,y) has scale p = 4^(-k) when p ≤ u < 4p.
The multiplicity uses the strict inequalities in the point construction.
Passing to an open dyadic bin discards a countable set only in the measure
calculation. Endpoints are never assumed to be non-hits at finite degrees.
-/

noncomputable section
namespace Reversals.Phase
open Set MeasureTheory Boundary
variable {b z j k : ℕ} {u η y : ℝ}

/-- Number of (h,a) labels, counted with their multiplicity. -/
def sizeAt (b : ℕ) (η : ℝ) := ∑' h : ℕ,
  if 1 < 2^(b+4+2*h)*η ∧ 2^(b+4+2*h)*η < 16 then (locations h).card else 0

def sample (y : ℝ) (b j : ℕ) := {u : ℝ | u < y ∧
  ∃ k : ℕ, scale k ≤ u ∧ u < 4*scale k ∧ j ≤ sizeAt b (1-scale k/u)}

def bad : Set ℝ :=
  Set.range (fun q : ℕ × ℕ => (1+cutoff (q.2+1))*scale q.1)

theorem scale_exists (hu : 0 < u) (hy : u < 4) :
    ∃ k : ℕ, scale k ≤ u ∧ u < 4*scale k := by
  have e : ∃ n : ℕ, scale n ≤ u := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hu (by norm_num : (1:ℝ)/4 < 1)
    exact ⟨n,hn.le⟩
  have hh := Nat.find_spec e
  refine ⟨Nat.find e,hh,?_⟩
  match he : Nat.find e with
  | 0 => simpa [scale] using hy
  | n+1 =>
    have hn := Nat.find_min e (m:=n) (by omega)
    rw [show 4*scale (n+1) = scale n by unfold scale; rw [pow_succ]; ring]
    exact lt_of_not_ge hn

theorem scale_unique {l : ℕ} (hk : scale k ≤ u) (hk' : u < 4*scale k)
    (hl : scale l ≤ u) (hl' : u < 4*scale l) : k=l := by
  have aux (a d : ℕ) (he : a < d) : 4*scale d ≤ scale a := by
    have := scale_le (show a+1 ≤ d from he)
    rw [← show 4*scale (a+1) = scale a by unfold scale; rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  exact le_antisymm (le_of_not_gt fun h => not_lt.mpr (aux _ _ h) (hl.trans_lt hk'))
    (le_of_not_gt fun h => not_lt.mpr (aux _ _ h) (hk.trans_lt hl'))

theorem size_zero : sizeAt b 0 = 0 := by simp [sizeAt,show ¬ (1:ℝ) < 0 by norm_num]

theorem size_bin (b : ℕ) (hz : Bin η z) : sizeAt b η = cluster b z := by
  unfold sizeAt
  rw [tsum_eq_sum (s:=Finset.range (z+1))]
  · unfold cluster
    apply Finset.sum_congr rfl
    intro h _
    simp only [active_iff hz,size]
  intro h hh
  exact if_neg fun he => hh (active_bound ((active_iff hz).mp he))

theorem cutoff_bounds (hj : 1 ≤ j) : 0 < cutoff j ∧ cutoff j ≤ 1 := by
  have h : (2:ℝ) ≤ 2^j := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  have hp : 0 < (2:ℝ)^j-1 := by linarith
  exact ⟨div_pos one_pos hp,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem good_bin (hu : scale k < u) (hg : u ∉ bad) : ∃ z, Bin (1-scale k/u) z := by
  have hp := scale_pos k
  have hu' := hp.trans hu
  let η := 1-scale k/u
  have hp' : 0 < η := sub_pos.mpr ((div_lt_one hu').mpr hu)
  have h1 : η < 1 := sub_lt_self _ (div_pos hp hu')
  have e : ∃ z : ℕ, 1 < 2^z*η := by
    obtain ⟨z,hz⟩ := pow_unbounded_of_one_lt (1/η) (by norm_num : (1:ℝ)<2)
    exact ⟨z,(div_lt_iff₀ hp').mp hz⟩
  have hh := Nat.find_spec e
  change ∃ z, Bin η z
  match he : Nat.find e with
  | 0 => rw [he,pow_zero,one_mul] at hh; linarith
  | z+1 =>
    rw [he] at hh
    have hn : 2^z * η ≤ 1 := le_of_not_gt (Nat.find_min e (m:=z) (by omega))
    refine ⟨z,lt_of_le_of_ne hn ?_,hh⟩
    intro eq
    cases z with
    | zero => rw [pow_zero,one_mul] at eq; linarith
    | succ z =>
      apply hg
      refine ⟨(k,z),?_⟩
      change (1+1/((2:ℝ)^(z+1)-1))*scale k = u
      have hw : (1:ℝ) < 2^(z+1) := one_lt_pow₀ (by norm_num) (by omega)
      have hw' : (2:ℝ)^(z+1)-1 ≠ 0 := by linarith
      unfold η at eq
      field_simp at eq ⊢
      linarith

theorem sample_iff (hy : 1 ≤ y) (hb : 1 ≤ b) (hj : 1 ≤ j) (hg : u ∉ bad) :
    u ∈ sample y b j ↔ u ∈ event y (cutoff (threshold b j)) := by
  have ht : 1 ≤ threshold b j := by unfold threshold; omega
  have hc := (cutoff_bounds ht).2
  rw [event_iff hy (by linarith)]
  constructor
  · rintro ⟨hu,k,hk,_,hs⟩
    rcases hk.eq_or_lt with h|h
    · rw [h,div_self ((scale_pos k).trans_le hk).ne',sub_self,size_zero] at hs
      omega
    obtain ⟨z,hz⟩ := good_bin h hg
    rw [size_bin _ hz,cluster_iff hz hj,eta_iff ((scale_pos k).trans h) ht] at hs
    exact ⟨hu,k,h,hs⟩
  · rintro ⟨hu,k,h,hk⟩
    obtain ⟨z,hz⟩ := good_bin h hg
    have he : u < 4*scale k :=
      hk.trans_le (mul_le_mul_of_nonneg_right (by linarith) (scale_pos k).le)
    refine ⟨hu,k,h.le,he,?_⟩
    rwa [size_bin _ hz,cluster_iff hz hj,eta_iff ((scale_pos k).trans h) ht]

theorem law (hy : 1 ≤ y) (hb : 1 ≤ b) (hj : 1 ≤ j) :
    volume.real (sample y b j) / y = tail y (cutoff (threshold b j)) := by
  have ht : 1 ≤ threshold b j := by unfold threshold; omega
  have hc := cutoff_bounds ht
  have he : sample y b j =ᵐ[volume] event y (cutoff (threshold b j)) := by
    apply ae_iff.mpr
    apply measure_mono_null _ ((Set.countable_range _).measure_zero volume :
      volume bad = 0)
    intro u hu
    by_contra! hg
    exact hu (propext (sample_iff hy hb hj hg))
  rw [measureReal_def,measure_congr he,← measureReal_def]
  exact tail_volume hy hc.1.le (by linarith)

/-- Equal weights for the three odd residue classes. -/
def mixedTail (y : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else
    (volume.real (sample y 4 j)/y + volume.real (sample y 6 j)/y +
     volume.real (sample y 8 j)/y)/3

def weight (y : ℝ) (j : ℕ) := mixedTail y j - mixedTail y (j+1)

theorem mixed_tail (hy : 1 ≤ y) (hj : 1 ≤ j) :
    mixedTail y j =
    (tail y (cutoff (threshold 4 j)) + tail y (cutoff (threshold 6 j)) +
      tail y (cutoff (threshold 8 j)))/3 := by
  rw [mixedTail,if_neg (by omega),law hy (by decide) hj,law hy (by decide) hj,
    law hy (by decide) hj]

theorem mixed_zero (hy : 1 ≤ y) : weight y 0 = 1 - first y := by
  rw [weight,mixed_tail hy (by decide : 1 ≤ 0+1)]
  norm_num [first,threshold,cutoff,mixedTail]

theorem monotone_event (y : ℝ) (b : ℕ) {i j : ℕ} (h : i ≤ j) :
    sample y b j ⊆ sample y b i := by
  rintro u ⟨hu,k,hk,hk',hj⟩
  exact ⟨hu,k,hk,hk',h.trans hj⟩

theorem sample_finite (y : ℝ) (b j : ℕ) : volume (sample y b j) ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono (t:=Ioo 0 y) ?_) ?_
  · rintro u ⟨hu,k,hk,_⟩
    exact ⟨(scale_pos _).trans_le hk,hu⟩
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

theorem weight_nonneg (hy : 1 ≤ y) (hy' : y ≤ 4) (j : ℕ) : 0 ≤ weight y j := by
  by_cases h : j = 0
  · rw [h,mixed_zero hy]
    linarith [(first_extrema hy hy').2]
  have hw (b : ℕ) : volume.real (sample y b (j+1)) / y ≤ volume.real (sample y b j) / y :=
    div_le_div_of_nonneg_right (ENNReal.toReal_mono (sample_finite y b j)
      (measure_mono (monotone_event _ _ (Nat.le_succ j)))) (by linarith)
  rw [weight,sub_nonneg,mixedTail,if_neg (by omega),mixedTail,if_neg h]
  linarith [hw 4,hw 6,hw 8]

theorem endpoint_weight (j : ℕ) : weight 1 j = weight 4 j := by
  have he (i : ℕ) : mixedTail 1 i = mixedTail 4 i := by
    by_cases h : i = 0
    · simp [h,mixedTail]
    have ha (b : ℕ) (hb : 1 ≤ b) :
        tail 1 (cutoff (threshold b i)) = tail 4 (cutoff (threshold b i)) := by
      have hc := cutoff_bounds (by unfold threshold; omega : 1 ≤ threshold b i)
      exact endpoints hc.1.le (by linarith)
    rw [mixed_tail le_rfl (by omega),mixed_tail (by norm_num : (1:ℝ) ≤ 4) (by omega),
      ha 4 (by decide),ha 6 (by decide),ha 8 (by decide)]
  rw [weight,weight,he,he]

def incidence (y a : ℝ) := 1 - weight y 0 * Poisson.mass a 0

theorem incidence_eq (hy : 1 ≤ y) (a : ℝ) :
    incidence y a = 1 - Real.exp (-a) * (1-first y) := by
  rw [incidence,mixed_zero hy,Poisson.mass_zero,mul_comm]

theorem extremes (hy : 1 ≤ y) (hy' : y ≤ 4) (a : ℝ) :
    incidence 1 a ≤ incidence y a ∧ incidence y a ≤ incidence (16/15) a ∧
      incidence 1 a < incidence (16/15) a := by
  rw [incidence_eq le_rfl,incidence_eq hy,incidence_eq (by norm_num : (1:ℝ) ≤ 16/15),
    first_exact.1,first_exact.2.1]
  obtain ⟨hl,hr⟩ := first_extrema hy hy'
  have hp := Real.exp_pos (-a)
  exact ⟨by nlinarith,by nlinarith,by linarith⟩

open Filter Topology in
theorem tail_limit (hy : 1 ≤ y) : Tendsto (mixedTail y) atTop (𝓝 0) := by
  have hb (b : ℕ) : Tendsto (fun j => tail y (cutoff (threshold b j))) atTop (𝓝 0) := by
    have ht : Tendsto (threshold b) atTop atTop := by
      rw [tendsto_atTop]
      intro a
      filter_upwards [eventually_ge_atTop (a+2)] with j hj
      unfold threshold; omega
    have hp := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp ht
    have hp' : Tendsto (fun j => (2:ℝ)^threshold b j - 1) atTop atTop := by
      rw [tendsto_atTop]
      intro a
      filter_upwards [(tendsto_atTop.mp hp) (a+1)] with j hj
      change a+1 ≤ (2:ℝ)^threshold b j at hj
      linarith
    have hc : Tendsto (fun j => cutoff (threshold b j)) atTop (𝓝 0) := by
      simpa only [cutoff,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hp'
    have h := (((tendsto_const_nhds (x:=y-1)).min hc).add (hc.div_const 3)).div_const y
    simpa only [min_eq_right (sub_nonneg.mpr hy),tail,zero_div,add_zero] using h
  have p := (((hb 4).add (hb 6)).add (hb 8)).div_const 3
  simp only [add_zero,zero_div] at p
  apply p.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  exact (mixed_tail hy hj).symm

theorem normalization (hy : 1 ≤ y) (hy' : y ≤ 4) : HasSum (weight y) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (weight_nonneg hy hy')]
  simp only [weight,Finset.sum_range_sub',show mixedTail y 0 = 1 by simp [mixedTail]]
  simpa only [sub_zero] using (tail_limit hy).const_sub 1

end Reversals.Phase
end
