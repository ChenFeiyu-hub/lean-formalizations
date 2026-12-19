import Std

/-!
# Interpolation and the five optimizer tests of Section 7

At λ = p/q we work with q times the cost difference. Here d = D - D*,
e = K* - K and v = V - V*. The graph input is a reduced rival with
controlled six-cycle count and no positive change in the endpoint gap.
The existence of the reduction by graph exchanges is a separate step.
-/
namespace Stability

def gap (q p d e v : Int) : Int :=
  (q-p)*d + (2*p-q)*(2*e) - 2*max (q-2*p) 0*v

/-- A reduced competitor has no common-edge deficit. At equal D the
reference maximizes V. Otherwise integrality pays for the surviving cycles. -/
theorem reduction (d e v h d' v' : Int) (positive : 1 ≤ h)
    (reduced : h*d' - v' ≤ h*d - e - v) (nonneg : 0 ≤ d')
    (cap : v' ≤ h) (tie : d' = 0 → v' ≤ 0) : e + v ≤ h*d := by
  by_cases z : d' = 0
  · have := tie z
    rw [z, Int.mul_zero] at reduced
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d' by omega) (show 0 ≤ h by omega)
    omega

private theorem product {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a*b ∧ (a*b=0 ↔ a=0 ∨ b=0) := by
  have lo := Int.mul_le_mul_of_nonneg_left hb ha
  rw [Int.mul_zero] at lo
  refine ⟨lo, ?_⟩
  constructor
  · intro hx
    by_cases z : a=0
    · exact .inl z
    by_cases w : b=0
    · exact .inr w
    have := Int.mul_lt_mul_of_pos_left (show 0 < b by omega) (show 0 < a by omega)
    rw [Int.mul_zero] at this
    omega
  · rintro (rfl|rfl) <;> simp

/-- The coefficient of d vanishes exactly at the lower endpoint. -/
theorem lower (q p d e v h : Int) (left : 2*p ≤ q) :
    gap q p d e v =
      ((4*h-1)*p - (2*h-1)*q)*d + 2*(q-2*p)*(h*d-e-v) := by
  unfold gap
  rw [show max (q - 2*p) 0 = q-2*p by omega]
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
  rw [Int.mul_left_comm h p d, Int.mul_left_comm h q d, Int.mul_left_comm p 2 e,
      Int.mul_left_comm q 2 e]
  omega

theorem endpoint (d e v h : Int) :
    gap (4*h-1) (2*h-1) d e v = 2*(h*d-e-v) := by
  rw [lower _ _ _ _ _ h (by omega), Int.mul_comm (4*h-1) (2*h-1)]
  rw [show 4*h-1-2*(2*h-1) = 1 by omega]
  simp

/-- Exact equality tests below the midpoint, including both endpoints. -/
theorem lowerTests {q p d e v h : Int} (left : 2*p ≤ q)
    (bound : (2*h-1)*q ≤ (4*h-1)*p) (hd : 0 ≤ d) (slack : e+v ≤ h*d) :
    0 ≤ gap q p d e v ∧
    (gap q p d e v = 0 ↔
      ((2*h-1)*q = (4*h-1)*p ∨ d=0) ∧ (2*p=q ∨ h*d=e+v)) := by
  rw [lower _ _ _ _ _ h left]
  have ha := product (show 0 ≤ (4*h-1)*p - (2*h-1)*q by omega) hd
  have hb := product (show 0 ≤ 2*(q-2*p) by omega) (show 0 ≤ h*d-e-v by omega)
  omega

theorem upperTests {q p d e v : Int} (right : q ≤ 2*p) (top : p ≤ q)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ gap q p d e v ∧ (gap q p d e v = 0 ↔ (p=q ∨ d=0) ∧ (2*p=q ∨ e=0)) := by
  unfold gap
  rw [show max (q-2*p) 0 = 0 by omega, Int.mul_zero, Int.zero_mul]
  have ha := product (show 0 ≤ q-p by omega) hd
  have hb := product (show 0 ≤ 2*p-q by omega) (show 0 ≤ 2*e by omega)
  omega

theorem commonInterval {q p d e v h : Int} (bound : (2*h-1)*q ≤ (4*h-1)*p)
    (top : p ≤ q) (hd : 0 ≤ d) (he : 0 ≤ e) (slack : e+v ≤ h*d) :
    0 ≤ gap q p d e v := by
  by_cases side : 2*p ≤ q
  · exact (lowerTests side bound hd slack).1
  · exact (upperTests (v:=v) (by omega) top hd he).1

/-- At h = 2 the five cases run from 3/7 to 1. -/
theorem fiveTests {q p d e v : Int} (hq : 0 < q) (lo : 3*q ≤ 7*p)
    (hi : p ≤ q) (hd : 0 ≤ d) (he : 0 ≤ e) (slack : e+v ≤ 2*d) :
    0 ≤ gap q p d e v ∧ (gap q p d e v = 0 ↔
      if 3*q = 7*p then 2*d = e+v
      else if 2*p < q then d=0 ∧ e+v=0
      else if 2*p = q then d=0
      else if p < q then d=0 ∧ e=0
      else e=0) := by
  by_cases side : 2*p ≤ q
  · have ht := lowerTests (h:=2) side (by omega) hd slack
    repeat' split
    all_goals omega
  · have ht := upperTests (v:=v) (by omega) hi hd he
    repeat' split
    all_goals omega

end Stability
