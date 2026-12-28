import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A weighted binomial-moment sieve for point probabilities

One first holds the sieve order fixed and lets the sample vary. Then one
lets the order grow. This avoids any uniform-in-order moment hypothesis. -/

set_option autoImplicit false
noncomputable section
namespace Reversals.Poisson

open Finset Filter Topology

def basis (k x : ℕ) : ℝ := x.choose k
def term (a : ℝ) (k : ℕ) : ℝ := a^k / k.factorial
def mass (a : ℝ) (k : ℕ) : ℝ := Real.exp (-a) * term a k
def point (t x : ℕ) : ℝ := if x = t then 1 else 0

theorem series (a : ℝ) : HasSum (term a) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ a

theorem mass_sum (a : ℝ) : HasSum (mass a) 1 := by
  simpa [mass,← Real.exp_add] using (series a).mul_left (Real.exp (-a))

theorem mass_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ mass a k := by
  unfold mass term
  positivity

@[simp] theorem mass_zero (a : ℝ) : mass a 0 = Real.exp (-a) := by
  simp [mass,term]

theorem basis_nonneg (k x : ℕ) : 0 ≤ basis k x := by
  unfold basis
  positivity

theorem point_nonneg (t x : ℕ) : 0 ≤ point t x := by
  unfold point
  split <;> norm_num

def partialSum (m d : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (-1:ℝ)^j * basis j d

theorem partial_succ (m d : ℕ) :
    partialSum m (d+1) = (-1:ℝ)^m * basis m d := by
  induction m with
  | zero => simp [partialSum,basis]
  | succ m ih =>
    unfold partialSum at *
    rw [sum_range_succ,ih,pow_succ]
    simp only [basis,Nat.choose_succ_succ,Nat.cast_add]
    ring

@[simp] theorem partial_zero (m : ℕ) : partialSum m 0 = 1 := by
  induction m with
  | zero => simp [partialSum,basis]
  | succ m ih =>
    unfold partialSum at *
    rw [sum_range_succ,ih]
    simp [basis]

theorem basis_shift (x t j : ℕ) :
    ((t+j).choose t : ℝ) * basis (t+j) x = basis t x * basis j (x-t) := by
  unfold basis
  rw [mul_comm]
  by_cases h : t+j ≤ x
  · have he := Nat.choose_mul h (show t ≤ t+j by omega)
    rw [Nat.add_sub_cancel_left] at he
    exact_mod_cast he
  · rw [Nat.choose_eq_zero_of_lt (by omega : x < t+j)]
    by_cases ht : x < t
    · rw [Nat.choose_eq_zero_of_lt ht]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : x-t < j)]
      simp

def truncation (t m x : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), ((-1:ℝ)^j * (t+j).choose t) * basis (t+j) x

theorem truncate_eq (t m x : ℕ) :
    truncation t m x = basis t x * partialSum m (x-t) := by
  unfold truncation partialSum
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_assoc,basis_shift]
  ring

theorem brackets (x t r : ℕ) :
    truncation t (2*r+1) x ≤ point t x ∧ point t x ≤ truncation t (2*r) x := by
  rw [truncate_eq,truncate_eq]
  rcases lt_trichotomy x t with h|h|h
  · simp [basis,Nat.choose_eq_zero_of_lt h,point,ne_of_lt h]
  · subst x
    simp [basis,point]
  · have he : x-t = (x-t-1)+1 := by omega
    rw [he,partial_succ,partial_succ,pow_succ,pow_mul]
    have hp := mul_nonneg (basis_nonneg t x) (basis_nonneg (2*r+1) (x-t-1))
    have hp' := mul_nonneg (basis_nonneg t x) (basis_nonneg (2*r) (x-t-1))
    simpa [point,Ne.symm (ne_of_lt h)] using And.intro (neg_nonpos.mpr hp) hp'

theorem term_shift (a : ℝ) (t j : ℕ) :
    ((t+j).choose t : ℝ) * term a (t+j) = term a t * term a j := by
  have hid : ((t+j).choose t : ℝ) * j.factorial * t.factorial = (t+j).factorial := by
    rw [Nat.add_comm t j]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j t
  have ht : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hh : ((t+j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (t+j).factorial_ne_zero
  unfold term
  rw [pow_add]
  field_simp
  rw [← hid]
  ring

def truncLimit (a b : ℝ) (t m : ℕ) :=
  ∑ j ∈ range (m+1), ((-1:ℝ)^j * (t+j).choose t) * (b * term a (t+j))

theorem limit_order (a b : ℝ) (t : ℕ) :
    Tendsto (truncLimit a b t) atTop (𝓝 (b * mass a t)) := by
  have hh := ((series (-a)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
    (b * term a t)
  rw [show b * mass a t = b * term a t * Real.exp (-a) by unfold mass; ring]
  refine hh.congr' (Eventually.of_forall ?_)
  intro m
  dsimp [Function.comp,truncLimit]
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [show ∀ y : ℝ, ((-1:ℝ)^j * ((t+j).choose t : ℝ)) * (b*y) =
    b * (-1:ℝ)^j * (((t+j).choose t : ℝ)*y) by intro y; ring,term_shift]
  simp only [term,show -a = (-1)*a by ring,mul_pow]
  ring

variable {Ω : Type*} (S : ℕ → Finset Ω) (w : ℕ → Ω → ℝ) (v : ℕ → Ω → ℕ)

def average (f : ℕ → ℝ) (N : ℕ) := ∑ u ∈ S N, w N u * f (v N u)

theorem truncate_average (t m N : ℕ) :
    average S w v (truncation t m) N =
    ∑ j ∈ range (m+1), ((-1:ℝ)^j * (t+j).choose t) * average S w v (basis (t+j)) N := by
  unfold average truncation
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  exact sum_congr rfl fun _ _ => by ring

theorem fixed_order {a b : ℝ}
    (h : ∀ k, Tendsto (average S w v (basis k)) atTop (𝓝 (b * term a k))) (t m : ℕ) :
    Tendsto (average S w v (truncation t m)) atTop (𝓝 (truncLimit a b t m)) := by
  simp_rw [show average S w v (truncation t m) =
    fun N => ∑ j ∈ range (m+1), ((-1:ℝ)^j * (t+j).choose t) *
      average S w v (basis (t+j)) N by funext N; exact truncate_average S w v t m N]
  exact tendsto_finset_sum _ fun j _ => (h (t+j)).const_mul _

theorem average_mono (hw : ∀ N, ∀ u ∈ S N, 0 ≤ w N u) {f g : ℕ → ℝ}
    (hle : ∀ x, f x ≤ g x) (N : ℕ) : average S w v f N ≤ average S w v g N :=
  sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hle _) (hw N u hu)

/-- Weighted scalar sieve. The weights need not be normalized. -/
theorem scalar {a b : ℝ} (hw : ∀ N, ∀ u ∈ S N, 0 ≤ w N u)
    (h : ∀ k, Tendsto (average S w v (basis k)) atTop (𝓝 (b * term a k))) (t : ℕ) :
    Tendsto (average S w v (point t)) atTop (𝓝 (b * mass a t)) := by
  have hl := limit_order a b t
  have he : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id_eq]; omega) tendsto_id
  have ho : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id_eq]; omega) tendsto_id
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨r,hr⟩ := ((tendsto_order.mp (hl.comp ho)).1 c hc).exists
    have hv := (tendsto_order.mp (fixed_order S w v h t (2*r+1))).1 c hr
    exact hv.mono fun N hn => hn.trans_le
      (average_mono S w v hw (fun x => (brackets x t r).1) N)
  · intro c hc
    obtain ⟨r,hr⟩ := ((tendsto_order.mp (hl.comp he)).2 c hc).exists
    have hv := (tendsto_order.mp (fixed_order S w v h t (2*r))).2 c hr
    exact hv.mono fun N hn => lt_of_le_of_lt
      (average_mono S w v hw (fun x => (brackets x t r).2) N) hn

end Reversals.Poisson
end
