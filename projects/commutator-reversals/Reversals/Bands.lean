import Reversals.Grid

/-! # From prefix counts to arithmetic tails

The intervals are open at the left and closed at the right. The endpoint
lemma in the next file removes the right endpoints on the relevant grid.
Every truncation error is bounded by an ordinary prefix of the same
weighted array, without a bound on individual weights.
-/

noncomputable section
namespace Reversals.Grid
open Filter Topology Finset Experiment Phase
open scoped Classical

variable {X P : ℕ → ℕ} {W : ℕ → ℕ → ℝ} {r : ℕ} {y c a u : ℝ}

def Inside (c u : ℝ) (k : ℕ) := scale k < u ∧ u ≤ (1+c)*scale k

def bandMass (x p r : ℕ) (w : ℕ → ℝ) (c : ℝ) : ℝ :=
  ∑ n ∈ odds x, if n%6=r ∧ ∃ k, Inside c ((n:ℝ)/p) k then w n else 0

def inc (x p r : ℕ) (w : ℕ → ℝ) (c : ℝ) (k : ℕ) : ℝ :=
  cdf x p r w ((1+c)*scale k) - cdf x p r w (scale k)

theorem past {k K : ℕ} (hc : c ≤ 3) (hu : Inside c u k) (hk : K < k) :
    u ≤ scale K := by
  cases k with
  | zero => omega
  | succ k => exact hu.2.trans ((right_le hc k).trans (scale_le (by omega)))

theorem unique_band {k l : ℕ} (hc : c ≤ 3) (hk : Inside c u k) (hl : Inside c u l) :
    k=l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (not_lt.mpr (past hc hl h) hk.1)
  · exact h
  · exact False.elim (not_lt.mpr (past hc hk h) hl.1)

theorem band_sum (x p r : ℕ) (w : ℕ → ℝ) (h0 : 0 ≤ c) (K : ℕ) :
    (∑ k ∈ range (K+1), inc x p r w c k) =
    ∑ n ∈ odds x, ∑ k ∈ range (K+1),
      if n%6=r ∧ Inside c ((n:ℝ)/p) k then w n else 0 := by
  unfold inc cdf
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
  have hs : scale k ≤ (1+c)*scale k := by nlinarith [scale_pos k]
  by_cases hr : n%6=r
  · by_cases h : (n:ℝ)/p ≤ scale k
    · simp [Inside,hr,h,h.trans hs,not_lt.mpr h]
    · simp [Inside,hr,h,lt_of_not_ge h]
  · simp [hr]

theorem band_point (K : ℕ) (hc : c ≤ 3) {w : ℝ} (hw : 0 ≤ w) (E : Prop) [Decidable E] :
    let v := ∑ k ∈ range (K+1), if E ∧ Inside c u k then w else 0
    let b := if E ∧ ∃ k, Inside c u k then w else 0
    v ≤ b ∧ b ≤ v + (if E ∧ u ≤ scale K then w else 0) := by
  dsimp only
  have ha : 0 ≤ (if E ∧ u ≤ scale K then w else 0) := by split <;> first | exact hw | exact le_rfl
  by_cases h : E ∧ ∃ k, Inside c u k
  · rw [if_pos h]
    obtain ⟨he,k,hk⟩ := h
    by_cases iv : k ∈ range (K+1)
    · rw [sum_eq_single_of_mem k iv, if_pos ⟨he,hk⟩]
      · exact ⟨le_rfl,le_add_of_nonneg_right ha⟩
      intro i _ hi
      exact if_neg fun h' => hi (unique_band hc h'.2 hk)
    · rw [sum_eq_zero,if_pos ⟨he,past hc hk (by simp at iv; omega)⟩,zero_add]
      · exact ⟨hw,le_rfl⟩
      intro i hi
      exact if_neg fun h' : E ∧ Inside c u i => iv ((unique_band hc h'.2 hk) ▸ hi)
  · have he (k : ℕ) : ¬ (E ∧ Inside c u k) := fun hg => h ⟨hg.1,k,hg.2⟩
    simp only [if_neg h,if_neg (he _),sum_const_zero,zero_add]
    exact ⟨le_rfl,ha⟩

theorem bracketing (x p r : ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (h0 : 0 ≤ c) (hc : c ≤ 3) (K : ℕ) :
    (∑ k ∈ range (K+1), inc x p r w c k) ≤ bandMass x p r w c ∧
    bandMass x p r w c ≤ (∑ k ∈ range (K+1), inc x p r w c k) + cdf x p r w (scale K) := by
  rw [band_sum _ _ _ _ h0, bandMass, cdf, ← sum_add_distrib]
  exact ⟨sum_le_sum fun n _ => (band_point (u:=(n:ℝ)/p) K hc (hw n) (n%6=r)).1,
    sum_le_sum fun n _ => (band_point (u:=(n:ℝ)/p) K hc (hw n) (n%6=r)).2⟩

def predInc (a y c : ℝ) (k : ℕ) :=
  a * share y ((1+c)*scale k) - a * share y (scale k)

theorem pred_sum (hy : 1 ≤ y) (hc : c ≤ 3) (a : ℝ) :
    Tendsto (fun K => ∑ k ∈ range (K+1), predInc a y c k) atTop
      (𝓝 (a * tail y c / 3)) := by
  have e0 : predInc a y c 0 = a * min (y-1) c / (3*y) := by
    have h : min y (1+c) = 1+min (y-1) c := by rw [min_def,min_def]; split_ifs <;> linarith
    simp only [predInc,scale,pow_zero,mul_one,share,h,min_eq_right hy]
    ring
  have es (k : ℕ) : predInc a y c (k+1) = ((c/4)*(1/4:ℝ)^k) * (a/(3*y)) := by
    have hs : scale k ≤ y := (scale_le (Nat.zero_le k)).trans (by simpa [scale] using hy)
    have he := (right_le hc k).trans hs
    have hf := (scale_le (Nat.le_succ k)).trans hs
    rw [predInc, share, share, min_eq_right he, min_eq_right hf,scale,pow_succ]
    ring
  simp_rw [sum_range_succ',e0,es]
  have ht := ((quarter_sum c).mul_right (a/(3*y))).tendsto_sum_nat.add_const
    (a * min (y-1) c / (3*y))
  convert ht using 2
  unfold tail
  ring

/-- A sufficient condition on ordinary cutoffs, with no conditioning on
the boundary count. -/
def PrefixLaw (X P : ℕ → ℕ) (r : ℕ) (W : ℕ → ℕ → ℝ) (y a : ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ z → Tendsto (fun N => cdf (X N) (P N) r (W N) z)
    atTop (𝓝 (a * share y z))

theorem band_limit (hy : 1 ≤ y) (hw : ∀ N n, 0 ≤ W N n)
    (h : PrefixLaw X P r W y a) (h0 : 0 ≤ c) (hc : c ≤ 3) :
    Tendsto (fun N => bandMass (X N) (P N) r (W N) c) atTop (𝓝 (a * tail y c / 3)) := by
  have hlim (K : ℕ) : Tendsto (fun N => ∑ k ∈ range (K+1), inc (X N) (P N) r (W N) c k)
      atTop (𝓝 (∑ k ∈ range (K+1), predInc a y c k)) :=
    tendsto_finset_sum _ fun k _ =>
      (h _ (mul_nonneg (by linarith) (scale_pos k).le)).sub (h _ (scale_pos k).le)
  have he : Tendsto (fun K => a * share y (scale K)) atTop (𝓝 0) := by
    have hl : Tendsto scale atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    simpa only [share,min_eq_right (show 0 ≤ y by linarith), zero_div,mul_zero] using
      (((tendsto_const_nhds (x:=y)).min hl).div_const (3*y)).const_mul a
  have hh := pred_sum hy hc a
  have hi := hh.add he
  rw [add_zero] at hi
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨K,hK⟩ := ((tendsto_order.mp hh).1 b hb).exists
    exact ((tendsto_order.mp (hlim K)).1 b hK).mono fun N hN =>
      hN.trans_le (bracketing _ _ _ _ (hw N) h0 hc K).1
  · intro b hb
    obtain ⟨K,hK⟩ := ((tendsto_order.mp hi).2 b hb).exists
    exact ((tendsto_order.mp ((hlim K).add (h _ (scale_pos K).le))).2 b hK).mono fun N hN =>
      lt_of_le_of_lt (bracketing _ _ _ _ (hw N) h0 hc K).2 hN

end Reversals.Grid
end
