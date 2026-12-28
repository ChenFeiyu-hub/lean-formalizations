import Reversals.Histogram
import Reversals.RareLimit

/-! # Counting the actual odd grid

The integer cutoff X is allowed to move with an odd power of two P.
All three residue classes are normalized by the same total number of odds.
-/

noncomputable section
namespace Reversals.Grid
open Experiment Filter Topology Finset

def Residue (r : ℕ) : Prop := r = 1 ∨ r = 3 ∨ r = 5

structure Track (X P : ℕ → ℕ) (y : ℝ) : Prop where
  dyadic : ∀ N, ∃ l : ℕ, P N = 2^(2*l+1)
  lower : ∀ N, P N ≤ X N
  upper : ∀ N, X N < 4 * P N
  growing : Tendsto P atTop atTop
  phase : Tendsto (fun N => (X N:ℝ)/P N) atTop (𝓝 y)

variable {X P : ℕ → ℕ} {x p r : ℕ} {y z : ℝ}

theorem Track.pos (h : Track X P y) (N : ℕ) : 0 < P N := by
  obtain ⟨l,hl⟩ := h.dyadic N
  rw [hl]
  positivity

theorem Track.grows (h : Track X P y) : Tendsto X atTop atTop :=
  tendsto_atTop_mono h.lower h.growing

theorem Track.bounds (h : Track X P y) : 1 ≤ y ∧ y ≤ 4 := by
  constructor
  · apply ge_of_tendsto h.phase
    exact Eventually.of_forall fun N => (one_le_div (by exact_mod_cast h.pos N)).mpr
      (by exact_mod_cast h.lower N)
  · apply le_of_tendsto h.phase
    exact Eventually.of_forall fun N => (div_le_iff₀ (by exact_mod_cast h.pos N : (0:ℝ) < P N)).mpr
      (by exact_mod_cast (h.upper N).le)

/-- Weight w already includes the normalizing factor. -/
def cdf (x p r : ℕ) (w : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ n ∈ odds x, if n%6 = r ∧ (n:ℝ)/p ≤ z then w n else 0

def share (y z : ℝ) := min y z / (3*y)

theorem odd_card (x : ℕ) : (odds x).card = (x+1)/2 := by
  unfold odds
  induction x with
  | zero => decide
  | succ x ih =>
    simp only [card_filter] at *
    rw [sum_range_succ,ih]
    split <;> omega

theorem residue_card (hr : Residue r) (x : ℕ) :
    ((range (x+1)).filter fun n => n%6 = r).card = (x+6-r)/6 := by
  induction x with
  | zero => rcases hr with rfl|rfl|rfl <;> decide
  | succ x ih =>
    simp only [card_filter] at *
    rw [sum_range_succ,ih]
    unfold Residue at hr
    split <;> omega

def last (x p : ℕ) (z : ℝ) : ℕ := min x ⌊z*p⌋₊

theorem cdf_one (hr : Residue r) (hp : 0 < p) (hz : 0 ≤ z) (x : ℕ) :
    cdf x p r (fun _ => atom x) z = (((last x p z + 6 - r)/6 : ℕ):ℝ) / (odds x).card := by
  have hf : ((odds x).filter fun n => n%6=r ∧ (n:ℝ)/p ≤ z) =
      (range (last x p z + 1)).filter fun n => n%6=r := by
    ext n
    simp only [odds,mem_filter,mem_range,Nat.lt_succ_iff,last,le_min_iff,
      div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < p),
      ← Nat.le_floor_iff (show 0 ≤ z*p by positivity)]
    unfold Residue at hr
    omega
  rw [cdf,← sum_filter,hf,sum_const,residue_card hr,nsmul_eq_mul,atom,mul_one_div]

theorem scale_limit {f g : ℕ → ℝ} {a C : ℝ} (h : Track X P y)
    (hg : Tendsto (fun N => g N / P N) atTop (𝓝 a))
    (hd : ∀ N, |f N - g N| ≤ C) :
    Tendsto (fun N => f N / P N) atTop (𝓝 a) := by
  have h0 : Tendsto (fun N => C/(P N:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.growing)).const_mul C
  apply Trials.transport hg h0
  intro N
  rw [← sub_div, abs_div,abs_of_nonneg (show 0 ≤ (P N:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (hd N) (Nat.cast_nonneg _)

theorem last_limit (h : Track X P y) (hz : 0 ≤ z) :
    Tendsto (fun N => (last (X N) (P N) z:ℝ) / P N) atTop (𝓝 (min y z)) := by
  have hz' : Tendsto (fun N => z*(P N:ℝ)/P N) atTop (𝓝 z) := by
    apply (tendsto_const_nhds (x:=z) (f:=atTop (α:=ℕ))).congr'
    exact Eventually.of_forall fun N => (mul_div_cancel_right₀ z
      (show (P N:ℝ) ≠ 0 by exact_mod_cast (h.pos N).ne')).symm
  have hf := scale_limit (f:=fun N => (⌊z*(P N:ℝ)⌋₊:ℝ)) h hz'
    (C:=1) (fun N => by
      rw [abs_sub_le_iff]
      constructor <;> linarith [Nat.floor_le (show 0 ≤ z*(P N:ℝ) by positivity),
        Nat.lt_floor_add_one (z*(P N:ℝ))])
  apply (h.phase.min hf).congr'
  exact Eventually.of_forall fun N => by
    simp only [last,Nat.cast_min,min_div_div_right (show (0:ℝ) ≤ (P N:ℝ) by positivity)]

theorem uniform (h : Track X P y) (hr : Residue r) (hz : 0 ≤ z) :
    Tendsto (fun N => cdf (X N) (P N) r (fun _ => atom (X N)) z)
      atTop (𝓝 (share y z)) := by
  have hd : Tendsto (fun N => ((odds (X N)).card:ℝ)/P N) atTop (𝓝 (y/2)) := by
    apply scale_limit (g:=fun N => (X N:ℝ)/2) (C:=1) h
    · simpa only [div_right_comm _ (2:ℝ)] using h.phase.div_const 2
    intro N
    rw [odd_card,abs_sub_le_iff]
    have h1 : (X N:ℝ) ≤ 2 * (((X N+1)/2:ℕ):ℝ) := by
      exact_mod_cast (show X N ≤ 2*((X N+1)/2) by omega)
    have h2 : 2 * (((X N+1)/2:ℕ):ℝ) ≤ (X N:ℝ)+1 := by
      exact_mod_cast (show 2*((X N+1)/2) ≤ X N+1 by omega)
    constructor <;> linarith
  have hn : Tendsto (fun N => (((last (X N) (P N) z + 6 - r)/6:ℕ):ℝ)/P N)
      atTop (𝓝 (min y z/6)) := by
    apply scale_limit (g:=fun N => (last (X N) (P N) z:ℝ)/6) (C:=1) h
    · simpa only [div_right_comm _ (6:ℝ)] using (last_limit h hz).div_const 6
    intro N
    generalize last (X N) (P N) z = d
    unfold Residue at hr
    rw [abs_sub_le_iff]
    have h1 : (d:ℝ) ≤ 6 * (((d+6-r)/6:ℕ):ℝ)+6 := by
      exact_mod_cast (show d ≤ 6*((d+6-r)/6)+6 by omega)
    have h2 : 6 * (((d+6-r)/6:ℕ):ℝ) ≤ (d:ℝ)+6 := by
      exact_mod_cast (show 6*((d+6-r)/6) ≤ d+6 by omega)
    constructor <;> linarith
  have hh := hn.div hd (by linarith [h.bounds.1])
  rw [show min y z / 6 / (y/2) = share y z by unfold share; ring] at hh
  apply hh.congr'
  exact Eventually.of_forall fun N => by
    simp only [Pi.div_apply]
    rw [cdf_one hr (h.pos N) hz,div_div_div_cancel_right₀ (by exact_mod_cast (h.pos N).ne' :
      (P N:ℝ) ≠ 0)]

end Reversals.Grid
end
