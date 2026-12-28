import Reversals.Primitives
import Reversals.LabelFormula

/-! # Cancellation in a single row of the signed product

Here x is the depth measured from the top bead n. A positive displacement
z may or may not carry the bead past n. The factors of value zero are
temporarily replaced by one. The collision test is handled separately.
-/

namespace Reversals.Fast
open Finset
set_option maxHeartbeats 2000000

def single (x z : ℕ) : ℤ :=
  if x<z then parity x * x.factorial * (z-x-1).factorial
  else parity z * ((x.factorial/(x-z).factorial:ℕ):ℤ)

theorem nz_eq {a b : ℕ} (h : a ≠ b) : (nz a b : ℝ) = a-(b:ℝ) := by
  simp [nz,h,Int.subNatNat_eq_coe]

theorem nz_pos (a b : ℕ) : (nz a b : ℝ) ≠ 0 := by
  by_cases h : a=b
  · simp [nz,h]
  rw [nz_eq h]
  exact sub_ne_zero.mpr (by exact_mod_cast h)

theorem parity_pow (k : ℕ) : (parity k : ℝ) = (-1:ℝ)^k := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases show k%2=0 ∨ k%2=1 by omega with h|h <;> simp [parity,h]

noncomputable section

def line (n x z : ℕ) : ℝ := ∏ y : Fin (n+1), (nz (y.val+z) x : ℝ)

theorem line_ne (n x z : ℕ) : line n x z ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => nz_pos _ _

theorem falling (x : ℕ) :
    (∏ y ∈ range (x+1), (nz y x : ℝ)) = (-1:ℝ)^x*x.factorial := by
  induction x with
  | zero => simp [nz]
  | succ x ih =>
    rw [prod_range_succ']
    have e (k : ℕ) : nz (k+1) (x+1) = nz k x := by simp [nz,Int.subNatNat_eq_coe]
    simp_rw [e]
    rw [ih,nz_eq (by omega : 0 ≠ x+1),pow_succ,Nat.factorial_succ]
    push_cast
    ring

theorem at_zero {n x : ℕ} (hx : x ≤ n) :
    line n x 0 = (-1:ℝ)^x * x.factorial * (n-x).factorial := by
  rw [line,Fin.prod_univ_eq_prod_range (fun y => (nz (y+0) x : ℝ))]
  simp only [Nat.add_zero]
  induction n, hx using Nat.le_induction with
  | base => simp [falling]
  | succ n hn ih =>
    rw [prod_range_succ, ih, nz_eq (by omega : n+1 ≠ x),
      show n+1-x=n-x+1 by omega,Nat.factorial_succ]
    push_cast [Nat.cast_sub hn]
    ring

theorem inside {n x z : ℕ} (hx : x ≤ n) (hz : z ≤ x) :
    line n x z = (-1:ℝ)^(x-z) * (x-z).factorial * (n-x+z).factorial := by
  have eq : line n x z = line n (x-z) 0 := by
    apply prod_congr rfl
    intro y _
    have he : y.val+z=x ↔ y.val=x-z := by omega
    simp only [nz,he,Nat.add_zero,Int.subNatNat_eq_coe]
    split
    · rfl
    · push_cast [Nat.cast_sub hz]
      ring
  rw [eq,at_zero (by omega),show n-(x-z)=n-x+z by omega]

theorem rising (n d : ℕ) :
    (∏ k ∈ range n, ((k:ℝ)+d+1)) * d.factorial = ((n+d).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,mul_right_comm,ih,Nat.succ_add,Nat.factorial_succ]
    push_cast
    ring

theorem outside {n x z : ℕ} (hx : x ≤ n) (hz : x < z) :
    line n x z * (z-x-1).factorial = ((n-x+z).factorial : ℝ) := by
  have e (k : Fin (n+1)) :
      (nz (k.val+z) x : ℝ) = (k.val:ℝ)+(z-x-1:ℕ)+1 := by
    rw [nz_eq (by omega)]
    push_cast [Nat.cast_sub (by omega : 1 ≤ z-x),Nat.cast_sub hz.le]
    ring
  unfold line
  simp_rw [e]
  rw [Fin.prod_univ_eq_prod_range (fun k => (k:ℝ)+(z-x-1:ℕ)+1),rising,
    show n+1+(z-x-1)=n-x+z by omega]

theorem single_eq {n x : ℕ} (hx : x ≤ n) (z : ℕ) :
    ((n-x+z).factorial:ℝ) / (n-x).factorial * (line n x 0 / line n x z) =
      (single x z : ℝ) := by
  have f : ((n-x).factorial:ℝ) ≠ 0 := by positivity
  rw [at_zero hx,div_mul_div_comm,div_eq_iff (mul_ne_zero f (line_ne _ _ _))]
  unfold single
  split
  · next h =>
    simp only [Int.cast_mul,parity_pow,Int.cast_natCast]
    rw [← outside hx h]
    ring
  · next h =>
    have hz : z ≤ x := by omega
    have e := Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le x z))
    have e' : (↑(x.factorial/(x-z).factorial:ℕ):ℝ)*(x-z).factorial = x.factorial := by
      exact_mod_cast e
    simp only [Int.cast_mul,parity_pow,Int.cast_natCast,inside hx hz]
    have hr : (-1:ℝ)^x = (-1:ℝ)^z * (-1:ℝ)^(x-z) := by
      rw [← pow_add,Nat.add_sub_of_le hz]
    rw [hr]
    linear_combination (-1:ℝ)^z * (-1:ℝ)^(x-z) * (n-x+z).factorial *
      (n-x).factorial * -e'

end
end Reversals.Fast
