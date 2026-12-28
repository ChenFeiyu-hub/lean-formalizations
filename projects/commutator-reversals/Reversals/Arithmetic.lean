import Reversals.Residues

/-! # Arithmetic count law on uniformly sampled odd degrees

The weighted version is used to derive mixed moments from estimates on
ordinary subintervals. All statements about the ideal arithmetic model
specialize unconditionally to the uniform grid.
-/

noncomputable section
namespace Reversals.Grid
open Filter Topology Experiment Phase Boundary Finset
open scoped Classical

variable {X P : ℕ → ℕ} {W : ℕ → ℕ → ℝ} {r j : ℕ} {y a : ℝ}

def select (x : ℕ) (w : ℕ → ℝ) (E : ℕ → Prop) : ℝ :=
  ∑ n ∈ odds x, if E n then w n else 0

def LocalLaw (X P : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (y a : ℝ) : Prop :=
  ∀ r, Residue r → PrefixLaw X P r W y a

theorem constant (h : Track X P y) :
    LocalLaw X P (fun N _ => atom (X N)) y 1 := by
  intro r hr z hz
  rw [one_mul]
  exact uniform h hr hz

theorem cover (n x : ℕ) (hn : n ∈ odds x) : Residue (n%6) := by
  simp only [odds,mem_filter] at hn
  unfold Residue
  omega

theorem whole (h : Track X P y) (N : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ odds (X N), w n) = cdf (X N) (P N) 1 w 4 + cdf (X N) (P N) 3 w 4
      + cdf (X N) (P N) 5 w 4 := by
  unfold cdf
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  have hn' := cover n _ hn
  have hu : (n:ℝ)/P N ≤ 4 := by
    apply (div_le_iff₀ (show 0 < (P N:ℝ) by exact_mod_cast h.pos _)).mpr
    simp only [odds,mem_filter,mem_range] at hn
    exact_mod_cast (show n ≤ 4*P N by have := h.upper N; omega)
  rcases hn' with he|he|he <;> simp [he,hu]

theorem total_limit (h : Track X P y) (hw : LocalLaw X P W y a) :
    Tendsto (fun N => ∑ n ∈ odds (X N), W N n) atTop (𝓝 a) := by
  have s := ((hw 1 (.inl rfl) 4 (by norm_num)).add (hw 3 (.inr (.inl rfl)) 4 (by norm_num))).add
    (hw 5 (.inr (.inr rfl)) 4 (by norm_num))
  have h0 : y ≠ 0 := by linarith [h.bounds.1]
  rw [share,min_eq_left h.bounds.2] at s
  convert s using 1
  · funext N
    exact whole h N _
  · congr 1
    field_simp
    ring

theorem decompose (h : Track X P y) (N : ℕ) (hj : 1 ≤ j) (w : ℕ → ℝ) :
    select (X N) w (Ideal j) =
      bandMass (X N) (P N) 1 w (cutoff (threshold 4 j)) +
      bandMass (X N) (P N) 3 w (cutoff (threshold 6 j)) +
      bandMass (X N) (P N) 5 w (cutoff (threshold 8 j)) := by
  unfold select bandMass
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  have he := full_iff h N hn hj
  rcases cover n _ hn with hr|hr|hr <;> norm_num [he,hr]

theorem ideal_limit (h : Track X P y) (hn : ∀ N n, 0 ≤ W N n)
    (hw : LocalLaw X P W y a) (j : ℕ) :
    Tendsto (fun N => select (X N) (W N) (Ideal j)) atTop (𝓝 (mixedTail y j * a)) := by
  by_cases hj : j=0
  · simp only [hj,select,Ideal,true_or,if_true,mixedTail,one_mul]
    exact total_limit h hw
  have hb (b r : ℕ) (h1 : 1 ≤ b) (hr : Residue r) :
      Tendsto (fun N => bandMass (X N) (P N) r (W N) (cutoff (threshold b j))) atTop
        (𝓝 (a * tail y (cutoff (threshold b j)) / 3)) := by
    have hc := cutoff_bounds (show 1 ≤ threshold b j by unfold threshold; omega)
    exact band_limit h.bounds.1 hn (hw r hr) hc.1.le (by linarith [hc.2])
  have hl := ((hb 4 1 (by decide) (.inl rfl)).add
    (hb 6 3 (by decide) (.inr (.inl rfl)))).add (hb 8 5 (by decide) (.inr (.inr rfl)))
  rw [mixed_tail h.bounds.1 (by omega : 1 ≤ j)]
  convert hl using 1
  · funext N
    exact decompose h N (by omega) _
  · congr 1
    ring

/-- No hypothesis about commutator counts is needed for the strict
interval model. -/
theorem arithmetic (h : Track X P y) (j : ℕ) :
    Tendsto (fun N => select (X N) (fun _ => atom (X N)) (Ideal j)) atTop
      (𝓝 (mixedTail y j)) := by
  simpa only [mul_one] using ideal_limit h (fun N _ => atom_nonneg (X N)) (constant h) j

end Reversals.Grid
end
