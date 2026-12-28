import Reversals.Arithmetic

/-! # Removing the exceptional grid points

The unweighted frequency of errors suffices. Each fixed binomial moment
on an exceptional set is controlled using one higher order on the entire
grid. Thus no uniformity as the order grows is required.
-/

noncomputable section
namespace Reversals.Grid
open Filter Topology Experiment Phase Boundary Finset Poisson
open scoped Classical

variable {X P : ℕ → ℕ} {B a y : ℝ}

def weighted (X : ℕ → ℕ) (B : ℝ) (k N n : ℕ) :=
  atom (X N) * basis k (bulk B n)

theorem positive (X : ℕ → ℕ) (B : ℝ) (k N n : ℕ) :
    0 ≤ weighted X B k N n := mul_nonneg (atom_nonneg _) (basis_nonneg _ _)

/-- Local bulk moments on ordinary prefixes of each residue class.
Order zero follows from finite residue counting. -/
def BulkMoments (X P : ℕ → ℕ) (B y a : ℝ) : Prop :=
  ∀ k, 1 ≤ k → LocalLaw X P (weighted X B k) y (term a k)

/-- The actual and ideal boundary counts have asymptotically equivalent
tail events on the grid for each fixed j. -/
def Mistake (B : ℝ) (j n : ℕ) : Prop := ¬ (j ≤ boundary B n ↔ Ideal j n)

def Rare (X : ℕ → ℕ) (B : ℝ) : Prop :=
  ∀ j, Tendsto (fun N => select (X N) (fun _ => atom (X N)) (Mistake B j)) atTop (𝓝 0)

theorem all_orders (h : Track X P y) (hm : BulkMoments X P B y a) (k : ℕ) :
    LocalLaw X P (weighted X B k) y (term a k) := by
  cases k with
  | zero =>
    have hw : weighted X B 0 = fun N _ => atom (X N) := by funext N n; simp [weighted,basis]
    rw [hw, show term a 0 = 1 by simp [term]]
    exact constant h
  | succ k => exact hm _ (Nat.succ_pos _)

theorem cap (b k : ℕ) {M : ℕ} (hM : 0 < M) :
    basis k b ≤ basis k (M+k) + ((k:ℝ)+1)/M * basis (k+1) b := by
  rcases le_or_gt b (M+k) with h|h
  · have ht : basis k b ≤ basis k (M+k) := by
      unfold basis
      exact_mod_cast Nat.choose_le_choose k h
    exact ht.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (basis_nonneg _ _)))
  have ht : b.choose k * M ≤ b.choose (k+1) * (k+1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  apply le_add_of_nonneg_of_le (basis_nonneg _ _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ) < M),mul_comm ((k:ℝ)+1)]
  unfold basis
  exact_mod_cast ht

theorem restrict_bound (E : ℕ → Prop) (k N : ℕ) {M : ℕ} (hM : 0 < M) :
    select (X N) (weighted X B k N) E ≤
      basis k (M+k) * select (X N) (fun _ => atom (X N)) E +
      ((k:ℝ)+1)/M * ∑ n ∈ odds (X N), weighted X B (k+1) N n := by
  rw [select,select,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  by_cases he : E n
  · simp only [if_pos he,weighted]
    have hv := mul_le_mul_of_nonneg_left (cap (bulk B n) k hM) (atom_nonneg (X N))
    linarith
  · simp only [if_neg he,mul_zero,zero_add]
    exact mul_nonneg (by positivity) (positive _ _ _ _ _)

theorem vanishing (h : Track X P y) (hm : BulkMoments X P B y a)
    (E : ℕ → Prop) (he : Tendsto (fun N => select (X N) (fun _ => atom (X N)) E)
      atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun N => select (X N) (weighted X B k N) E) atTop (𝓝 0) := by
  have hl : Tendsto (fun M : ℕ => ((k:ℝ)+1)/M * term a (k+1)) atTop (𝓝 0) := by
    have hd : Tendsto (fun M : ℕ => (M:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,mul_zero,zero_mul] using
      ((hd.const_mul ((k:ℝ)+1)).mul_const (term a (k+1)))
  have ht := total_limit h (all_orders h hm (k+1))
  rw [tendsto_order]
  constructor
  · intro b hb
    apply Eventually.of_forall
    intro N
    exact hb.trans_le (sum_nonneg fun n _ => by split; exact positive _ _ _ _ _; exact le_rfl)
  · intro b hb
    obtain ⟨M,hM,hb'⟩ := ((eventually_gt_atTop (0:ℕ)).and ((tendsto_order.mp hl).2 b hb)).exists
    have hh := (he.const_mul (basis k (M+k))).add (ht.const_mul (((k:ℝ)+1)/M))
    rw [mul_zero,zero_add] at hh
    exact ((tendsto_order.mp hh).2 b hb').mono fun N hN =>
      lt_of_le_of_lt (restrict_bound _ _ _ hM) hN

theorem tail_average (h : Track X P y) (hm : BulkMoments X P B y a)
    (he : Rare X B) (j k : ℕ) :
    Tendsto (fun N => select (X N) (weighted X B k N) (fun n => j ≤ boundary B n)) atTop
      (𝓝 (mixedTail y j * term a k)) := by
  have hi := ideal_limit h (positive X B k) (all_orders h hm k) j
  apply Trials.transport hi (vanishing h hm _ (he j) k)
  intro N
  unfold select
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  have hn := positive X B k N n
  by_cases hr : j ≤ boundary B n <;> by_cases hs : Ideal j n <;>
    simp [Mistake,hr,hs,abs_of_nonneg hn]

theorem moment_split (X : ℕ → ℕ) (B : ℝ) (j k N : ℕ) :
    average (fun N => odds (X N)) (Experiment.restrict B X j) (fun _ n => bulk B n) (basis k) N =
    select (X N) (weighted X B k N) (fun n => j ≤ boundary B n) -
    select (X N) (weighted X B k N) (fun n => j+1 ≤ boundary B n) := by
  unfold average select
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  unfold weighted Experiment.restrict
  split_ifs <;> first | omega | ring

theorem derive (h : Track X P y) (hm : BulkMoments X P B y a) (he : Rare X B) :
    Input X B y a := by
  intro j k
  rw [weight,sub_mul]
  apply ((tail_average h hm he j k).sub (tail_average h hm he (j+1) k)).congr'
  exact Eventually.of_forall fun N => (moment_split X B j k N).symm

/-- Conditional total-variation convergence of the actual odd-degree
histogram. The two analytic inputs do not assume joint convergence. -/
theorem limit (h : Track X P y) (hm : BulkMoments X P B y Intensity.total)
    (he : Rare X B) :
    Tendsto (fun N => ∑' t, |histogram (X N) t - limitMass y Intensity.total t|) atTop (𝓝 0) :=
  count_law h.grows h.bounds.1 h.bounds.2 (derive h hm he)

end Reversals.Grid
end
