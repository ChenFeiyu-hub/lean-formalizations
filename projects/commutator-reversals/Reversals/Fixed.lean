import Reversals.Quadrature

/-! # Integer bounds for the logarithm

Use 27 terms of -log(1-q), with 0 ≤ q ≤ 1/2. Each operation in the
summation rounds down at scale 10^12. The error 8000 in the same units
covers all rounding and the analytic remainder.
-/

namespace Reversals.Numerics
open Real Finset
set_option maxHeartbeats 2000000

def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accumulate f n + f n

theorem cast_sum (f : ℕ → ℕ) (m : ℕ) :
    (accumulate f m:ℝ) = ∑ i ∈ range m, (f i:ℝ) := by
  induction m with
  | zero => simp [accumulate]
  | succ m ih => rw [accumulate,Nat.cast_add,ih,sum_range_succ]

def precision : ℕ := 1000000000000
def digits : ℕ := 1000000000

def rounded (a b i : ℕ) := precision * a^(i+1) / (b^(i+1)*(i+1))
def series (a b : ℕ) := accumulate (rounded a b) 27
def index (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => if 2^(m+1) ≤ q then m+1 else index q m

def level (u v : ℕ) :=
  let q := (v-u)/u
  if q < 2^12 then index q 11 else Nat.log 2 q

theorem index_eq {q : ℕ} (hq : 0 < q) (m : ℕ) (hb : q < 2^(m+1)) :
    index q m = Nat.log 2 q := by
  induction m with
  | zero =>
    rw [index]
    exact (Nat.log_eq_of_pow_le_of_lt_pow (by simpa) hb).symm
  | succ m ih =>
    rw [index]
    split
    · exact (Nat.log_eq_of_pow_le_of_lt_pow (by assumption) hb).symm
    · exact ih (by omega)

theorem level_eq {u v : ℕ} (h : 0 < (v-u)/u) : level u v = Nat.log 2 ((v-u)/u) := by
  unfold level
  dsimp only
  split
  · exact index_eq h 11 (by assumption)
  rfl
def baseLog (u v : ℕ) :=
  level u v * series 1 2 + series (v-u-2^(level u v)*u) (v-u)
def allowance (u v : ℕ) := 8000 * (level u v + 1)
def top (u v : ℕ) := baseLog u v + allowance u v
def bot (u v : ℕ) := baseLog u v - allowance u v
def numerator (u : ℕ) := digits * precision * u^2
def lower (u v : ℕ) := numerator u / ((v-2*u)^2 * top u v)
def upper (u v : ℕ) :=
  if u = 0 then 0 else numerator u / ((v-2*u)^2 * bot u v) + 1

theorem divide (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hp,div_le_iff₀ hp,mul_comm _ (b:ℝ)]
  constructor
  · exact_mod_cast Nat.mul_div_le a b
  rw [mul_comm _ (b:ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem term_bound (a b i : ℕ) (hb : 0 < b) :
    |(rounded a b i:ℝ) - precision * (((a:ℝ)/b)^(i+1)/(i+1))| ≤ 1 := by
  have h := divide (precision * a^(i+1)) (b^(i+1)*(i+1)) (by positivity)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h
  rw [rounded,div_pow,div_div,← mul_div_assoc,abs_le]
  constructor <;> linarith [h.1,h.2]

theorem log_bound (a b : ℕ) (hb : 0 < b) (ha : 2*a ≤ b) :
    |(series a b:ℝ) - precision * (-log (1-(a:ℝ)/b))| ≤ 8000 := by
  let q := (a:ℝ)/b
  have hq : 0 ≤ q := by unfold q; positivity
  have hl : q ≤ 1/2 := by
    rw [show q=(a:ℝ)/b by rfl,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh : 2*(a:ℝ) ≤ b := by exact_mod_cast ha
    linarith
  let t := ∑ i ∈ range 27, q^(i+1)/(i+1)
  have ht : |(series a b:ℝ)-precision*t| ≤ 27 := by
    rw [series,cast_sum]
    unfold t
    rw [mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have hs : (∑ _i ∈ range 27, (1:ℝ)) = 27 := by simp
    exact (sum_le_sum fun i _ => term_bound a b i hb).trans hs.le
  have hx := abs_log_sub_add_sum_range_le (show |q| < 1 by rw [abs_of_nonneg hq]; linarith) 27
  rw [abs_of_nonneg hq] at hx
  change |t+log (1-q)| ≤ q^(27+1)/(1-q) at hx
  have hr : |t+log (1-q)| ≤ (1/2:ℝ)^27 := by
    refine hx.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-q)]
    have hv := pow_le_pow_left₀ hq hl 28
    norm_num at hv ⊢
    linarith
  rw [abs_le] at ht hr ⊢
  change -(8000:ℝ) ≤ (series a b:ℝ)-precision*(-log (1-q)) ∧
    (series a b:ℝ)-precision*(-log (1-q)) ≤ 8000
  unfold precision at ht ⊢
  push_cast at ht ⊢
  constructor <;> linarith [ht.1,ht.2,hr.1,hr.2]

theorem log_two : |(series 1 2:ℝ)-precision * log 2| ≤ 8000 := by
  simpa only [Nat.cast_one,Nat.cast_ofNat,show (1:ℝ)-1/2=2⁻¹ by norm_num,
    Real.log_inv,neg_neg] using log_bound 1 2 (by decide) (by decide)

end Reversals.Numerics
