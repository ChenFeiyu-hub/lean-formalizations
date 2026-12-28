import Reversals.Fast

/-! # A reduction rule for three distinct starts ending above the staircase

This is a speed-up of integer evaluation. The general rule still handles
coincident starts and paths through the original staircase.
-/

namespace Reversals.Fast
set_option maxHeartbeats 2000000

def mag (a x : ℕ) := x.factorial * (a-x-1).factorial * a
def top (a b c i j k : ℕ) :=
  mag a i*mag b j*mag c k*topPair a b i j*topPair a c i k*topPair b c j k
def distinct (a b c i j k : ℕ) :=
  exactDiv (parity (i+j+k) * (top a b c i j k:ℤ)) (bot a b c i j k)

def quick (a b c i j k : ℕ) :=
  if i<a ∧ j<b ∧ k<c ∧ i≠j ∧ i≠k ∧ j≠k then distinct a b c i j k
  else fast a b c i j k

variable {a b c i j k : ℕ}

theorem sign_add (i j : ℕ) : parity (i+j) = parity i * parity j := by
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_mul,parity_pow,parity_pow,parity_pow,pow_add]

theorem top_eq (hi : i<a) (hj : j<b) (hk : k<c) (p : i≠j) (q : i≠k) (r : j≠k) :
    num i j k (displace a b c i j k) = parity (i+j+k) * (top a b c i j k:ℤ) := by
  have h (x y w : ℕ) (he : x<w) : nz (y+w) x = ((w+y-x:ℕ):ℤ) := by
    rw [nz,if_neg (by omega),Int.subNatNat_eq_coe,Nat.cast_sub (by omega)]
    push_cast
    ring
  have e (x w : ℕ) (_he : x<w) : ((w+x-x:ℕ):ℤ) = w := by omega
  simp only [num,times,displace,if_pos rfl,if_neg p,if_neg q,if_neg r,if_neg (Ne.symm p),
    if_neg (Ne.symm q),if_neg (Ne.symm r),if_neg (show ¬ (k=i ∨ k=j) by omega),
    ↓reduceIte,add_zero,zero_add,single,if_pos hi,if_pos hj,if_pos hk,
    fun y => h i y _ hi,fun y => h j y _ hj,fun y => h k y _ hk,e i _ hi,e j _ hj,e k _ hk,top,mag,topPair,
    sign_add,Nat.cast_mul]
  ring

def ordered (a b x y : ℕ) : ℤ := if x<y then botPair a b x y else 1

theorem bot_swap (a b i j : ℕ) : botPair a b i j = botPair b a j i := by
  simp only [botPair,Int.subNatNat_eq_coe,Nat.cast_add]
  ring

theorem join_pair (a b : ℕ) (p : i≠j) :
    ordered a b i j * ordered b a j i = botPair a b i j := by
  rcases lt_or_gt_of_ne p with l|l
  · simp [ordered,l,not_lt.mpr l.le]
  simp [ordered,l,not_lt.mpr l.le,bot_swap b a j i]

theorem bot_eq (a b c : ℕ) (p : i≠j) (q : i≠k) (r : j≠k) :
    den i j k (displace a b c i j k) = bot a b c i j k := by
  let z := displace a b c i j k
  change times i j k (fun x => times i j k (fun y => ordered (z x) (z y) x y)) = _
  have diag (x u : ℕ) : ordered u u x x = 1 := if_neg (by omega)
  simp only [z,times,displace,if_pos rfl,if_neg p,if_neg q,if_neg r,if_neg (Ne.symm p),
    if_neg (Ne.symm q),if_neg (Ne.symm r),if_neg (show ¬ (k=i ∨ k=j) by omega),
    ↓reduceIte,add_zero,zero_add,diag,one_mul,mul_one,bot]
  rw [← join_pair a b p,← join_pair a c q,← join_pair b c r]
  ring

theorem quick_eq (a b c i j k : ℕ) : quick a b c i j k = fast a b c i j k := by
  unfold quick
  split
  · next he =>
    obtain ⟨hi,hj,hk,p,q,r⟩ := he
    have hh : test i j k (displace a b c i j k) = true := by
      simp [test,ok,displace,p,q,r,Ne.symm p,Ne.symm q,Ne.symm r,hi,hj,hk]
    simp only [fast,hh,↓reduceIte,top_eq hi hj hk p q r,bot_eq a b c p q r,distinct]
  · rfl

end Reversals.Fast
