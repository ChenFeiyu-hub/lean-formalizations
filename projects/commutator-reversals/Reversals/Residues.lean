import Reversals.Bands

/-! # The finite strict arithmetic model

The event uses the powers 8,32,128,... even before taking limits. It is
independent of the cutoff X. The cutoff only enters the change of scale.
No rounding at a countably exceptional endpoint is used on the odd grid.
-/

noncomputable section
namespace Reversals.Grid
open Filter Topology Experiment Phase Boundary
open scoped Classical

variable {X P : ℕ → ℕ} {n k l h r j : ℕ} {y c : ℝ}

def power (l : ℕ) : ℝ := 2^(2*l+1)

theorem power_pos (l : ℕ) : 0 < power l := by unfold power; positivity

theorem power_succ (l : ℕ) : power (l+1) = 4*power l := by
  unfold power
  rw [show 2*(l+1)+1 = 2*l+1+2 by omega,pow_add]
  ring

theorem power_mono (h : k ≤ l) : power k ≤ power l :=
  pow_le_pow_right₀ (by norm_num) (by omega)

theorem rescale (l k : ℕ) : power (l+k)*scale k = power l := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [← Nat.add_assoc, power_succ,
      show scale (k+1) = scale k / 4 by unfold scale; rw [pow_succ]; ring]
    rw [← ih]
    ring

theorem before (h : l < k) : power l * scale k ≤ 1/2 := by
  have hp := mul_le_mul_of_nonneg_right (power_mono (show l+1 ≤ k by omega)) (scale_pos k).le
  rw [power_succ,mul_assoc] at hp
  have he := rescale 0 k
  rw [zero_add, show power 0 = 2 by norm_num [power]] at he
  linarith

theorem no_endpoint (hn : n%2=1) (hn' : 1 < n) (hl : 1 ≤ h) :
    (n:ℝ) ≠ (1+cutoff h)*power l := by
  intro e
  have hp : (1:ℕ) ≤ 2^h := Nat.two_pow_pos _
  have ht : 1 < (2:ℝ)^h := one_lt_pow₀ (by norm_num) (by omega)
  have he : n*(2^h-1) = 2^(h+(2*l+1)) := by
    have ha : (n:ℝ)*((2:ℝ)^h-1) = 2^(h+(2*l+1)) := by
      rw [e,pow_add,cutoff,power]
      field_simp [show (2:ℝ)^h-1 ≠ 0 by linarith]
    have hh : (((n*(2^h-1):ℕ)):ℝ) = ((2^(h+(2*l+1)):ℕ):ℝ) := by
      push_cast [Nat.cast_sub hp]
      exact ha
    exact_mod_cast hh
  have hodd : Odd n := ⟨n/2,by omega⟩
  have he1 := ((Nat.coprime_two_right.mpr hodd).pow_right (h+(2*l+1))).eq_one_of_dvd
    ⟨_,he.symm⟩
  omega

def InWindow (n : ℕ) (c : ℝ) : Prop :=
  ∃ d, power (d+1) < n ∧ (n:ℝ) < (1+c)*power (d+1)

theorem windows (hn : n%2=1) (hu : (n:ℝ) < 4*power l) (hh : 2 ≤ h) :
    InWindow n (cutoff h) ↔ ∃ k, Inside (cutoff h) ((n:ℝ)/power l) k := by
  have hpos := power_pos l
  have hc : 0 < cutoff h ∧ cutoff h ≤ 1/3 := by
    have h4 : (4:ℝ) ≤ 2^h := by
      have ha := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh
      norm_num at ha
      exact ha
    exact ⟨(cutoff_bounds (by omega : 1 ≤ h)).1,
      (div_le_iff₀ (by linarith : (0:ℝ) < 2^h-1)).mpr (by linarith)⟩
  have iff (k : ℕ) : Inside (cutoff h) ((n:ℝ)/power l) k ↔
      power l * scale k < n ∧ (n:ℝ) ≤ (1+cutoff h)*(power l * scale k) := by
    rw [Inside,lt_div_iff₀ hpos,div_le_iff₀ hpos,mul_assoc,mul_comm (scale k)]
  constructor
  · rintro ⟨d,hd,ht⟩
    have hle : d+1 ≤ l := by
      apply le_of_not_gt
      intro hlt
      have h1 := power_mono (Nat.succ_le_of_lt hlt)
      rw [power_succ] at h1
      linarith
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ⟨k,(iff k).mpr (by rw [rescale]; exact ⟨hd,ht.le⟩)⟩
  · rintro ⟨k,hk⟩
    obtain ⟨hs,he⟩ := (iff k).mp hk
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hk' : k ≤ l := by
      apply le_of_not_gt
      intro hlt
      have h2 := before hlt
      nlinarith [hc.1,hc.2]
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk'
    rw [hi,add_comm k i,rescale] at hs he
    cases i with
    | zero =>
      rw [show power 0 = 2 by norm_num [power]] at hs he
      have ha : n < 3 := by exact_mod_cast (show (n:ℝ) < 3 by linarith [hc.2])
      have hb : 2 < n := by exact_mod_cast hs
      omega
    | succ i =>
      have hn' : 1 < n := by
        have h2 := power_mono (show 0 ≤ i+1 by omega)
        rw [show power 0 = 2 by norm_num [power]] at h2
        exact_mod_cast (show (1:ℝ) < n by linarith)
      exact ⟨i,hs,lt_of_le_of_ne he (no_endpoint hn hn' (by omega))⟩

def Ideal (j n : ℕ) := j=0 ∨ InWindow n (cutoff (threshold (n%6+3) j))

theorem small (hn : n < 8) (hj : 1 ≤ j) : ¬ Ideal j n := by
  rintro (h | ⟨d,hd,_⟩)
  · omega
  have h1 := power_mono (show 1 ≤ d+1 by omega)
  have h2 : (n:ℝ) < 8 := by exact_mod_cast hn
  rw [show power 1 = 8 by norm_num [power]] at h1
  linarith

theorem full_iff (h : Track X P y) (N : ℕ) (hn : n ∈ odds (X N)) (hj : 1 ≤ j) :
    Ideal j n ↔ ∃ k, Inside (cutoff (threshold (n%6+3) j)) ((n:ℝ)/P N) k := by
  obtain ⟨l,hl⟩ := h.dyadic N
  simp only [odds,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff] at hn
  have he : (P N:ℝ) = power l := by rw [hl]; unfold power; push_cast; rfl
  rw [Ideal,or_iff_right (by omega),he]
  apply windows hn.2
  · rw [← he]
    exact_mod_cast (hn.1.trans_lt (h.upper N))
  unfold threshold
  omega

theorem avoids_bad (l : ℕ) (hn : n%2=1) (hn' : 1 < n) :
    (n:ℝ)/power l ∉ bad := by
  rintro ⟨⟨i,j⟩,hi⟩
  change (1+cutoff (j+1))*scale i = (n:ℝ)/power l at hi
  rw [eq_div_iff (power_pos _).ne', mul_assoc, mul_comm (scale i)] at hi
  rcases le_or_gt i l with h|h
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
    rw [hm,add_comm i m,rescale] at hi
    exact no_endpoint hn hn' (by omega) hi.symm
  have hc := cutoff_bounds (Nat.succ_pos j)
  have hs := before h
  have ht : (1:ℝ) < n := by exact_mod_cast hn'
  nlinarith [hc.1,hc.2]

/-- At the actual power of an odd degree the strict interval test counts
the same points as the construction with multiplicity in the paper. -/
theorem ideal_size (hn : n%2=1) (hl : power (l+1) ≤ (n:ℝ))
    (hu : (n:ℝ) < 4*power (l+1)) (j : ℕ) :
    Ideal j n ↔ j ≤ sizeAt (n%6+3) (1-power (l+1)/n) := by
  by_cases hj : j=0
  · simp [hj,Ideal]
  have h0 := power_pos (l+1)
  have h1 : 1 < n := by
    have hh := power_mono (show 1 ≤ l+1 by omega)
    rw [show power 1 = 8 by norm_num [power]] at hh
    exact_mod_cast (show (1:ℝ) < n by linarith)
  let u := (n:ℝ)/power (l+1)
  let b := n%6+3
  let t := threshold b j
  have ht : 2 ≤ t := by unfold t threshold b; omega
  have hc := cutoff_bounds (by omega : 1 ≤ t)
  have h2 : 1 ≤ u := (one_le_div h0).mpr hl
  have h3 : u < 4 := (div_lt_iff₀ h0).mpr hu
  have h4 := avoids_bad (l+1) hn h1
  have hd (k : ℕ) : u ≠ (1+cutoff t)*scale k := by
    intro e
    apply h4
    exact ⟨(k,t-1),by simp only [Nat.sub_add_cancel (show 1 ≤ t by omega)]; exact e.symm⟩
  have hs : Ideal j n ↔ u ∈ sample 4 b j := by
    rw [sample_iff (by norm_num) (by unfold b; omega) (by omega) h4,
      event_iff (by norm_num) (by linarith [hc.2] : cutoff t ≤ 3),
      and_iff_right h3,Ideal,or_iff_right hj,windows hn hu ht]
    refine exists_congr fun k => and_congr Iff.rfl ?_
    exact ⟨fun h => lt_of_le_of_ne h (hd k),le_of_lt⟩
  rw [hs]
  have he : 1-scale 0/u = 1-power (l+1)/n := by simp [u,scale,div_eq_mul_inv]
  have hk : scale 0 ≤ u := by simpa [scale] using h2
  have hk' : u < 4*scale 0 := by simpa [scale] using h3
  constructor
  · rintro ⟨_,k,hk1,hk2,hsize⟩
    rwa [scale_unique hk1 hk2 hk hk',he] at hsize
  exact fun h => ⟨h3,0,hk,hk',by rwa [he]⟩

end Reversals.Grid
end
