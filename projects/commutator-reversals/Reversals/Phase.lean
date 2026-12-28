import Reversals.Cluster

/-! # Volume of the arithmetic phase and extrema of the incidence

The scale is represented by a power of 1/4. The use of open intervals
excludes endpoints explicitly. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Phase
open Set MeasureTheory Boundary
variable {u y c η : ℝ} {m n : ℕ}

def scale (n : ℕ) := (1/4:ℝ)^n
def piece (c : ℝ) (n : ℕ) := Ioo (scale (n+1)) ((1+c)*scale (n+1))
def event (y c : ℝ) := (⋃ n : ℕ, piece c n) ∪ Ioo 1 (1+min (y-1) c)
def tail (y c : ℝ) := (min (y-1) c+c/3)/y
def cutoff (j : ℕ) : ℝ := 1/(2^j-1)
def first (y : ℝ) := (tail y (1/15) + tail y (1/63) + tail y (1/255))/3

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_le (h : m ≤ n) : scale n ≤ scale m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem right_le (hc : c ≤ 3) (n : ℕ) : (1+c)*scale (n+1) ≤ scale n := by
  calc
    _ ≤ 4*scale (n+1) :=
      mul_le_mul_of_nonneg_right (by linarith) (scale_pos _).le
    _ = _ := by unfold scale; rw [pow_succ]; ring

theorem piece_disjoint (hc : c ≤ 3) : Pairwise (Function.onFun Disjoint (piece c)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h|h
  · exact (not_lt.mpr ((right_le hc j).trans (scale_le h))) (hx.1.trans hy.2)
  · exact (not_lt.mpr ((right_le hc i).trans (scale_le h))) (hy.1.trans hx.2)

theorem piece_volume (c : ℝ) (n : ℕ) :
    volume (piece c n) = ENNReal.ofReal ((c/4)*(1/4:ℝ)^n) := by
  rw [piece,Real.volume_Ioo,scale,pow_succ]
  congr 1
  ring

theorem quarter_sum (c : ℝ) : HasSum (fun n : ℕ => (c/4)*(1/4:ℝ)^n) (c/3) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).mul_left (c/4)
  rwa [show c/4 * (1-1/4)⁻¹ = c/3 by ring] at h

theorem previous_volume (h0 : 0 ≤ c) (hc : c ≤ 3) :
    volume (⋃ n : ℕ, piece c n) = ENNReal.ofReal (c/3) := by
  rw [measure_iUnion (piece_disjoint hc) (fun _ => measurableSet_Ioo)]
  simp_rw [piece_volume]
  exact ((ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (quarter_sum c).summable).symm.trans (congrArg ENNReal.ofReal (quarter_sum c).tsum_eq))

theorem tail_volume (hy : 1 ≤ y) (h0 : 0 ≤ c) (hc : c ≤ 3) :
    volume.real (event y c) / y = tail y c := by
  have hd : Disjoint (⋃ n : ℕ, piece c n) (Ioo 1 (1+min (y-1) c)) := by
    rw [Set.disjoint_iUnion_left]
    intro n
    refine Set.disjoint_left.mpr ?_
    intro x hx hyx
    have hu : (1+c)*scale (n+1) ≤ 1 :=
      (right_le hc n).trans (by simpa [scale] using scale_le (Nat.zero_le n))
    exact (not_lt.mpr hu) (hyx.1.trans hx.2)
  have hm : 0 ≤ min (y-1) c := le_min (sub_nonneg.mpr hy) h0
  rw [measureReal_def,event,measure_union hd measurableSet_Ioo,previous_volume h0 hc,
    Real.volume_Ioo,add_sub_cancel_left,← ENNReal.ofReal_add (by positivity) hm,
    ENNReal.toReal_ofReal (by positivity),tail,add_comm (c/3)]

/-- Membership in the phase event is equivalent to membership in one of
the bands at scales 1, 1/4, 1/16, ... with the top band clipped at y. -/
theorem event_iff (hy : 1 ≤ y) (hc : c ≤ 3) :
    u ∈ event y c ↔ u < y ∧ ∃ k : ℕ, scale k < u ∧ u < (1+c)*scale k := by
  have he : 1+min (y-1) c = min y (1+c) := by
    rw [min_def,min_def]
    split_ifs <;> linarith
  rw [event,he,mem_union,mem_iUnion,mem_Ioo,lt_min_iff]
  constructor
  · rintro (⟨k,hk⟩|hh)
    · have hu : (1+c)*scale (k+1) ≤ 1 :=
        (right_le hc k).trans (by simpa [scale] using scale_le (Nat.zero_le k))
      exact ⟨hk.2.trans_le (hu.trans hy),k+1,hk⟩
    · exact ⟨hh.2.1,0,by simpa [scale] using And.intro hh.1 hh.2.2⟩
  · rintro ⟨hu,k,h1,h2⟩
    cases k with
    | zero => right; simp [scale] at h1 h2; exact ⟨h1,hu,h2⟩
    | succ k => exact Or.inl ⟨k,h1,h2⟩

theorem bin_tail (hz : Bin η n) (j : ℕ) : j ≤ n ↔ η < 1 / (2:ℝ)^j := by
  rw [lt_div_iff₀ (by positivity),mul_comm]
  have hp : 0 < η := pos_of_mul_pos_right (zero_lt_one.trans hz.2) (by positivity)
  have hmon : Monotone (fun k : ℕ => (2:ℝ)^k*η) :=
    fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hp.le
  constructor
  · exact fun h => (hmon h).trans_lt hz.1
  · intro h
    by_contra! hn
    exact (not_lt.mpr (h.trans_le le_rfl).le) (hz.2.trans_le (hmon hn))

theorem cluster_iff {b j : ℕ} (hz : Bin η n) (hj : 1 ≤ j) :
    j ≤ cluster b n ↔ η < 1 / (2:ℝ)^(threshold b j) := by
  rw [cluster_tail hj,bin_tail hz]

theorem eta_iff (hu : 0 < u) {p : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    1-p/u < 1/(2:ℝ)^j ↔ u < (1+cutoff j)*p := by
  have h2 : (1:ℝ) < 2^j := one_lt_pow₀ (by norm_num) (by omega)
  have hg : 0 < (2:ℝ)^j-1 := by linarith
  rw [cutoff]
  field_simp
  rw [div_lt_div_iff₀ hu (by positivity),lt_div_iff₀ hg]
  constructor <;> intro <;> linarith

theorem endpoints (hc : 0 ≤ c) (hb : c ≤ 3) : tail 1 c = tail 4 c := by
  rw [tail,tail,sub_self,min_eq_left hc,min_eq_right (by linarith : c ≤ 4-1)]
  ring

theorem first_exact :
    first 1 = 463/48195 ∧ first (16/15) = 463/12852 ∧ first 4 = 463/48195 := by
  norm_num [first,tail,min_def]

theorem first_extrema (hy : 1 ≤ y) (hy' : y ≤ 4) :
    463/48195 ≤ first y ∧ first y ≤ 463/12852 := by
  have hp : 0 < y := by linarith
  rw [first,tail,tail,tail,← add_div,← add_div,← div_mul_eq_div_div]
  rw [le_div_iff₀ (by positivity : 0 < y*3),div_le_iff₀ (by positivity : 0 < y*3)]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem no_hit (a : ℝ) (h : ℝ) :
    1-Poisson.mass a 0 * (1-h) = 1-Real.exp (-a)*(1-h) := by rw [Poisson.mass_zero]

theorem new_incidence (y a : ℝ) :
    Real.exp (-a)/3 * ((tail y (1/15)-tail y (1/63)) +
       (tail y (1/63)-tail y (1/255))) =
    Real.exp (-a)/3 * (tail y (1/15)-tail y (1/255)) := by ring

end Reversals.Phase
end
