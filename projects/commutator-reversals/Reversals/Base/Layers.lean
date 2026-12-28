import Reversals.Model

/-! # Two-row ratios and the strict hook bound -/

set_option autoImplicit false

noncomputable section
namespace Reversals.Detect
open Finset Equiv.Perm Named
variable {K : Type} [Field K] {n : ℕ}

namespace Spectrum
variable (A : Spectrum K n)

theorem dim_ne (i : CycleType n) : (A.dim i:K) ≠ 0 := by
  rw [← A.deg]
  exact A.nonzero i

theorem dim_pos (i : CycleType n) : 0 < A.dim i := by
  by_contra! h
  exact A.dim_ne i (by rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero])

end Spectrum
end Reversals.Detect
end

namespace ShapesData
set_option maxHeartbeats 4000000

theorem pascal_nn (n j : Nat) : 0 ≤ pascal n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [pascal]
  | succ n ih =>
    cases j with
    | zero => simp [pascal]
    | succ j => exact Int.add_nonneg (ih j) (ih (j+1))

theorem pascal_pos {n j : Nat} (h : j ≤ n) : 0 < pascal n j := by
  induction n generalizing j with
  | zero => have : j = 0 := by omega
            simp [this,pascal]
  | succ n ih =>
    cases j with
    | zero => simp [pascal]
    | succ j => exact Int.add_pos_of_pos_of_nonneg (ih (by omega)) (pascal_nn n (j+1))

theorem bin_pos {n k : Int} (_hk : 0 ≤ k) (hk' : k ≤ n) : 0 < bin n k :=
  pascal_pos (by omega)

def d (n k : Int) : Int := (n+2-k)*(n+1-2*k)*bin (n+2) k

theorem d_pos {n k : Int} (hk : 0 ≤ k) (hn : 2*k ≤ n) : 0 < d n k :=
  Int.mul_pos (Int.mul_pos (by omega) (by omega)) (bin_pos hk (by omega))

theorem d_step {n k : Int} (hk : 0 ≤ k) (hn : 0 ≤ n) :
    (k+1)*(n+1-2*k)*d n (k+1) = (n+1-k)*(n+1-2*(k+1))*d n k := by
  unfold d
  calc
    _ = (n+1-k)*(n+1-2*(k+1))*(n+1-2*k)*((k+1)*bin (n+2) (k+1)) := by ring
    _ = _ := by rw [bin_step (by omega) hk]; ring

end ShapesData

namespace ShapesData
set_option maxHeartbeats 5000000

def up (n k : Int) := (n+1-k)*(n+1-2*(k+1))
def down (n k : Int) := (k+1)*(n+1-2*k)

theorem down_pos {n k : Int} (hk : 0 ≤ k) (hn : 2*k ≤ n) : 0 < down n k :=
  Int.mul_pos (by omega) (by omega)

theorem up_pos {n k : Int} (hk : 0 ≤ k) (hn : 2*(k+1) ≤ n) : 0 < up n k :=
  Int.mul_pos (by omega) (by omega)

theorem diff (n i : Int) :
    up n i - down n i = (n-2*i)*(n-2*i) - (n+2) := by
  unfold up down; ring

theorem stepD {n i : Int} (hi : 0 ≤ i) (hn : 0 ≤ n) :
    down n i * d n (i+1) = up n i * d n i := d_step hi hn

theorem endpoints (n i k : Int) :
    4 * (up n i * up n k - down n i * down n k) =
      2 * (n+1-2*i + (n-1-2*k)) * (n+1) *
        ((n-2*i)*(n-2*k) - (n+2)) := by
  unfold up down; ring

end ShapesData

namespace ShapesData
set_option maxHeartbeats 3000000

theorem bin_raise {n k : Int} (hn : 0 ≤ n) (hk : 1 ≤ k) :
    bin (n+1) k = bin n k + bin n (k-1) := by
  unfold bin
  rw [show (n+1).toNat = n.toNat+1 by omega]
  conv => lhs; arg 2; rw [show k.toNat = (k-1).toNat+1 by omega]
  rw [pascal,show (k-1).toNat+1 = k.toNat by omega,Int.add_comm]

theorem raise_mul {n k : Int} (hn : 0 ≤ n) (hk : 1 ≤ k) :
    (n+1-k)*bin (n+1) k = (n+1)*bin n k := by
  rw [bin_raise hn hk, Int.mul_add, bin_back hn hk]; ring

theorem raise_two {n k : Int} (hn : 0 ≤ n) (hk : 1 ≤ k) :
    (n+1-k)*((n+2-k)*bin (n+2) k) = ((n+1)*(n+2))*bin n k := by
  have e := raise_mul (n:=n+1) (by omega) hk
  rw [show n+1+1=n+2 by omega] at e
  rw [e, Int.mul_left_comm, raise_mul hn hk, ← Int.mul_assoc, Int.mul_comm (n+2)]

theorem scale_D {n k : Int} (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    d n k = (n+1)*(n+2)*D n k := by
  have m : 0 ≤ n := by omega
  apply Int.eq_of_mul_eq_mul_left (a:=n+1-k) (by omega)
  unfold d D
  calc
    _ = (n+1-2*k)*((n+1-k)*((n+2-k)*bin (n+2) k)) := by ring
    _ = (n+1)*(n+2)*((n+1-k)*bin n k-(n+1-k)*bin n (k-1)) := by
      rw [raise_two m hk,bin_back m hk]; ring
    _ = _ := by ring

end ShapesData

namespace ShapesData.Shapes
set_option maxHeartbeats 4500000

private theorem lower_m {m t b : Int} (h : b ≤ m*t) (pw : 0 ≤ t) :
    m * ((m+1)*(t+1)-b) ≤ (t+m+1)*(m*(t+1)-b) := by
  have ht : 0 ≤ t+1 := by
    omega
  have u := Int.mul_nonneg ht (by omega : 0 ≤ m*t-b)
  have eq : (t+m+1)*(m*(t+1)-b) - m * ((m+1)*(t+1)-b) =
      (t+1)*(m*t-b) := by ring
  omega

private theorem upper_t {m t b h : Int} (e : (m-1)*t ≤ b)
    (f : b ≤ h*t) (pt : 0 < t) :
    (m*(t+1)-b)*(t+h) ≤ (t+m)*(m*t-(b-h)) := by
  have eq : (t+m)*(m*t-(b-h)) - (m*(t+1)-b)*(t+h) =
      (h-m)*(b-(m-1)*t) := by ring
  by_cases w : b=(m-1)*t
  · rw [show b-(m-1)*t=0 by omega,Int.mul_zero] at eq;omega
  have hw : 0 ≤ h-m := by
    by_cases u : h < m
    · have := Int.mul_le_mul_of_nonneg_right (by omega : h ≤ m-1) (by omega : 0 ≤ t)
      omega
    omega
  have := Int.mul_nonneg hw (by omega : 0 ≤ b-(m-1)*t)
  omega

private theorem move_col {m t b h U V Z : Int} (e : (m-1)*t ≤ b)
    (f : b ≤ h*t) (pt : 0 < t) (ph : 0 ≤ h) (pm : 1 ≤ m)
    (up : 0 ≤ U) (step : (m*t-(b-h))*U ≤ Z*(t+h)*V) :
    (m*(t+1)-b)*U ≤ Z*((t+m)*V) := by
  apply Int.le_of_mul_le_mul_left _ (by omega : 0 < t+h)
  calc
    _ = (m*(t+1)-b)*(t+h)*U := by ring
    _ ≤ (t+m)*(m*t-(b-h))*U := Int.mul_le_mul_of_nonneg_right (upper_t e f pt) up
    _ = (t+m)*((m*t-(b-h))*U) := by ring
    _ ≤ (t+m)*(Z*(t+h)*V) := Int.mul_le_mul_of_nonneg_left step (by omega)
    _ = _ := by ring

theorem sweep_bound (l : Shape) {a : Nat} (cap : ∀ r ∈ l, r ≤ a)
    (p t z m : Nat) (ht : a+1=p+t) (hp : 1 ≤ p) :
    (((m:Int)+1)*((t:Int)+1)-leftCells l p) * (sweep l a p t z : Int) * fac m ≤
       (z:Int)*fac (t+m+1) := by
  cases t with
  | zero =>
    have c := cells_bound l cap ht
    simp at c
    simp [sweep,c,Nat.factorial_succ,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  | succ t =>
    have cells := cells_bound l cap ht
    have step := cells_step l hp
    by_cases g : (m:Int)*((t:Int)+1) ≤ leftCells l p
    · have w : (leftCells l p:Int) ≤ (height l p:Int)*((t:Int)+1) := by
        have r : (leftCells l p:Int) ≤ ((height l p*(t+1):Nat):Int) := by omega
        simpa using r
      have f := sweep_bound l cap (p+1) t (z*(t+1+height l p)) m (by omega) (by omega)
      rw [sweep_step,show a+1-p=t+1 by omega,
          show t+1+m+1=t+m+1+1 by omega,fs (t+m+1)]
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] at f ⊢
      rw [Int.mul_assoc, show (t:Int)+m+1+1=(t:Int)+1+(m+1) by omega]
      rw [Int.mul_assoc,show (leftCells l (p+1):Int)=leftCells l p-(height l p:Int) by omega] at f
      apply move_col _ w (by omega) (by omega) (by omega)
        (Int.mul_nonneg (by omega) (Int.le_of_lt (fac_pos m))) f
      simpa using g
    cases m with
    | zero => simp at g
    | succ m =>
      have f := sweep_bound l cap p (t+1) z m ht hp
      rw [show t+1+(m+1)+1=t+1+m+1+1 by omega,fs (t+1+m+1),fs m]
      simp only [Int.natCast_add,Int.natCast_one] at g f ⊢
      let U : Int := sweep l a p (t+1) z
      have w := lower_m (m:=(m:Int)+1) (t:=(t:Int)+1) (b:=leftCells l p)
        (by omega) (by omega)
      have hU : 0 ≤ U*fac m := Int.mul_nonneg (by dsimp [U];omega) (Int.le_of_lt (fac_pos m))
      calc
        _ = ((m:Int)+1)*(((m:Int)+1+1)*((t:Int)+1+1)-leftCells l p)*(U*fac m) := by dsimp [U];ring
        _ ≤ ((t:Int)+1+(m+1)+1)*(((m:Int)+1)*((t:Int)+1+1)-leftCells l p)*(U*fac m) :=
           Int.mul_le_mul_of_nonneg_right w hU
        _ = ((t:Int)+1+(m+1)+1)*((((m:Int)+1)*((t:Int)+1+1)-leftCells l p)*U*fac m) := by ring
        _ ≤ ((t:Int)+1+(m+1)+1)*((z:Int)*fac (t+1+m+1)) := Int.mul_le_mul_of_nonneg_left f (by omega)
        _ = _ := by ring
termination_by t+m
decreasing_by all_goals omega

theorem row_bound {a b : Nat} {l : Shape} (h : Fits b a l) (m : Nat) :
    (((m:Int)+1)*((a:Int)+1)-b) * (hooks (a::l) : Int) * fac m ≤
       (hooks l:Int)*fac (a+m+1) := by
  obtain ⟨hb,hc⟩ := cells_total h
  have w := sweep_bound l hc 1 a (hooks l) m (by omega) (by omega)
  rw [hb] at w
  exact w
end ShapesData.Shapes

namespace ShapesData.Shapes
set_option maxHeartbeats 5000000

theorem sweep_mul (l : Shape) (a p t z k : Nat) :
    sweep l a p t (z*k) = sweep l a p t z * k := by
  induction t generalizing p z with
  | zero => rfl
  | succ t ih =>
    rw [sweep_step,sweep_step,Nat.mul_right_comm,ih]

theorem coarse (l : Shape) (a p t z b : Nat) (h : a+1=p+t) (hl : l.length ≤ b)
    (hz : (z:Int) ≤ fac b) : (sweep l a p t z : Int) ≤ fac (t+b) := by
  induction t generalizing p z with
  | zero => simpa [sweep] using hz
  | succ t ih =>
    have w : height l p ≤ b := Nat.le_trans (List.length_filter_le _ _) hl
    have e : (t+1+height l p:Int) ≤ (t:Int)+b+1 := by omega
    have m := ih (p+1) z (by omega) hz
    rw [sweep_step,show a+1-p=t+1 by omega]
    rw [sweep_mul,Int.natCast_mul,show t+1+b=t+b+1 by omega,fs,Int.mul_comm]
    simp only [Int.natCast_add,Int.natCast_one]
    exact Int.mul_le_mul e m (by omega) (by omega)

theorem hooks_upper {a b : Nat} {l : Shape} (h : Fits b a l) : (hooks l:Int) ≤ fac b := by
  induction h with
  | nil => decide
  | @cons r n cap l hr _ t ih =>
    exact coarse l r 1 r (hooks l) n (by omega) (shape_height t).2 ih

theorem narrow {a b : Nat} {l : Shape} (h : Fits b a l) (ha : 1 ≤ a) :
    ((a:Int)-b+l.length) * (hooks (a::l):Int) ≤ (hooks l:Int)*((a:Int)+l.length)*fac a := by
  obtain ⟨hb,hc⟩ := cells_total h
  have ht := (shape_height h).1
  have step := cells_step l (p:=1) (by omega)
  have u := sweep_bound l hc 2 (a-1) (hooks l*(a+l.length)) 0 (by omega) (by omega)
  have e : hooks (a::l) = sweep l a 2 (a-1) (hooks l*(a+l.length)) := by
    change sweep l a 1 a (hooks l) = _
    conv => lhs; arg 4; rw [show a=a-1+1 by omega]
    rw [sweep_step,ht]
    simp
  rw [e]
  simp only [Nat.add_zero,show a-1+1=a by omega,Int.natCast_zero,Int.natCast_add,Int.natCast_mul,
    Int.zero_add,Int.one_mul,show fac 0=1 by rfl,Int.mul_one] at u
  rwa [show ((a-1:Nat):Int)+1-leftCells l (1+1)=(a:Int)-b+l.length by omega] at u

theorem strict_layer {a b : Nat} {l : Shape} (h : Fits b a l)
    (hb : 1 ≤ b) (hw : b ≤ a) (hl : 2 ≤ l.length) :
    hooks (a::l) < hooks [a,b] := by
  have e := narrow h (by omega)
  have f := hooks_upper h
  have g := hook_D a b hw
  rw [fs] at g
  have u := Int.mul_pos (by omega : 0 < (b:Int)) (by omega : 0 < (l.length:Int)-1)
  have v : ((a:Int)+l.length)*((a:Int)-b+1) < ((a:Int)+1)*((a:Int)-b+l.length) := by
    have eq : ((a:Int)+1)*((a:Int)-b+l.length) - ((a:Int)+l.length)*((a:Int)-b+1) =
       (b:Int)*((l.length:Int)-1) := by ring
    omega
  have pa := fac_pos a
  have pb := fac_pos b
  have p : 0 < ((a:Int)-b+1)*((a:Int)-b+l.length) := Int.mul_pos (by omega) (by omega)
  suffices (hooks (a::l):Int) < (hooks [a,b]:Int) by omega
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt p)
  calc
    _ = ((a:Int)-b+1)*(((a:Int)-b+l.length)*(hooks (a::l):Int)) := by ring
    _ ≤ ((a:Int)-b+1)*((hooks l:Int)*((a:Int)+l.length)*fac a) :=
      Int.mul_le_mul_of_nonneg_left e (by omega)
    _ = (hooks l:Int) * (((a:Int)+l.length)*((a:Int)-b+1)*fac a) := by ring
    _ ≤ fac b * (((a:Int)+l.length)*((a:Int)-b+1)*fac a) :=
      Int.mul_le_mul_of_nonneg_right f (Int.mul_nonneg
        (Int.mul_nonneg (by omega) (by omega)) (by omega))
    _ < fac b * ((((a:Int)+1)*((a:Int)-b+l.length))*fac a) :=
      Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_right v pa) pb
    _ = (fac b * (((a:Int)+1)*fac a))*((a:Int)-b+l.length) := by ring
    _ = _ := by rw [← g];ring

theorem one_layer {a b : Nat} {l : Shape} (h : Fits b a l)
    (hb : 1 ≤ b) (hw : b ≤ a) :
    l = [b] ∨ hooks (a::l) < hooks [a,b] := by
  by_cases e : 2 ≤ l.length
  · exact Or.inr (strict_layer h hb hw e)
  left
  cases h with
  | nil => omega
  | cons _ _ rest =>
    cases rest with
    | nil => rfl
    | cons => simp at e

end ShapesData.Shapes
