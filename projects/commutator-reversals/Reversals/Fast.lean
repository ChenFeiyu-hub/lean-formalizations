import Reversals.Cancellation

/-! # An exact integer evaluator for the score of a triple

An assignment occupies at most three starts. The function times counts
each occupied start once, while displacement retains the three labels.
All division is justified for individual summands, before summation.
-/

namespace Reversals.Fast
open Finset Alt Young Beads
set_option maxHeartbeats 2400000

def num (i j k : ℕ) (z : ℕ → ℕ) :=
  times i j k (fun x => single x (z x) * times i j k (fun y => nz (y+z x) x))

def fast (a b c i j k : ℕ) : ℤ :=
  let z := displace a b c i j k
  if test i j k z then exactDiv (num i j k z) (den i j k z) else 0

def total (a b c N : ℕ) := addUp (fun i => addUp (fun j =>
  addUp (fun k => fast a b c i j k) N) N) N

variable {n : ℕ} (a b c : ℕ) (i j k : Index n)

def starts : Finset (Index n) := {k,j,i}
def disp : Vec (n+1) := fun x => displace a b c i j k x.val

theorem times_eq (g : ℕ → ℤ) :
    (times i j k g : ℝ) = ∏ x ∈ starts i j k, (g x.val : ℝ) := by
  unfold starts times
  by_cases h : j=i
  · subst j
    by_cases h' : k=i
    · subst k; simp
    simp [h',Fin.val_inj,mul_comm]
  by_cases h' : k=i
  · subst k
    simp [Fin.val_inj,h,Ne.symm h,mul_comm]
  by_cases h'' : k=j
  · subst k; simp [Fin.val_inj,h,mul_comm]
  simp [Fin.val_inj,h,h',h'',mul_comm,mul_left_comm,mul_assoc]

theorem supported : Supported (disp a b c i j k) (starts i j k) := by
  intro x hx
  simp only [starts,mem_insert,mem_singleton,not_or] at hx
  simp [disp,displace,Fin.val_inj,hx.1,hx.2.1,hx.2.2]

theorem ok_iff (x : Index n) (d : ℕ) :
    ok i j k x d = true ↔ ∀ y ∉ starts i j k, y.val+d ≠ x.val := by
  simp only [ok,decide_eq_true_eq,starts,mem_insert,mem_singleton]
  constructor
  · intro h y hy
    simp only [not_or] at hy
    have h1 := mt Fin.ext hy.1
    have h2 := mt Fin.ext hy.2.1
    have h3 := mt Fin.ext hy.2.2
    omega
  · intro h
    by_contra! hh
    let y : Index n := ⟨x.val-d,by omega⟩
    have hy : y.val+d=x.val := by dsimp [y]; omega
    exact h y (by
      simp only [not_or]
      refine ⟨?_,?_,?_⟩ <;> intro he <;> rw [he] at hy <;> omega) hy

theorem clear_iff :
    test i j k (displace a b c i j k) = true ↔ Clear (disp a b c i j k) (starts i j k) := by
  simp only [test,Bool.and_eq_true,ok_iff,Clear,disp]
  constructor
  · rintro ⟨⟨hi,hj⟩,hk⟩ x hx
    simp only [starts,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  intro h
  exact ⟨⟨h i (by simp [starts]), h j (by simp [starts])⟩,h k (by simp [starts])⟩

theorem numerator (z : ℕ → ℕ) : (num i j k z : ℝ) =
    ∏ x ∈ starts i j k, (single x (z x) : ℝ) * part (starts i j k) x (z x) := by
  simp only [num,times_eq,Int.cast_mul,part]

theorem denominator (z : ℕ → ℕ) : (den i j k z : ℝ) =
    square (starts i j k) (starts i j k) (denPair (fun x => z x.val)) := by
  simp only [den,times_eq,Int.subNatNat_eq_coe,square,denPair,Int.cast_ite,Int.cast_mul,
    Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.cast_add,Int.cast_one,Fin.lt_def]

theorem exact_div {x y t : ℤ} (he : (t:ℝ) = (x:ℝ) / y) :
    (exactDiv x y : ℝ) = t := by
  unfold exactDiv
  split
  · next h =>
    rw [he,h]
    simp
  · next h =>
    have h' : t*y=x := by
      exact_mod_cast (eq_div_iff (show (y:ℝ) ≠ 0 by exact_mod_cast h)).mp he
    rw [← h',Int.mul_ediv_cancel _ h]

theorem displacement (x : Index n) :
    disp a b c i j k x =
    (if i=x then a else 0)+(if j=x then b else 0)+(if k=x then c else 0) := by
  simp [disp,displace,Fin.val_inj,eq_comm]

theorem total_shift (h : a+b+c=n) : ∑ x, disp a b c i j k x = n := by
  simp [displacement,sum_add_distrib,h]

theorem fast_eq (h : a+b+c=n) :
    (fast a b c i j k : ℝ) = quotient (base (disp a b c i j k)) := by
  have hs := supported a b c i j k
  simp only [fast]
  split
  · next hc =>
    obtain ⟨t,ht⟩ := integral _ (total_shift a b c i j k h)
    rw [← ht]
    apply exact_div
    rw [ht,compressed _ _ hs ((clear_iff a b c i j k).mp hc),numerator,denominator]
    rfl
  · next hc => rw [outside_collision _ _ hs (mt (clear_iff a b c i j k).mpr hc),Int.cast_zero]

theorem addUp_eq (g : ℕ → ℤ) (N : ℕ) : (addUp g N:ℝ) = ∑ i : Fin N, (g i.val:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (g i:ℝ))]
  induction N with
  | zero => simp [addUp]
  | succ N ih => rw [addUp,Int.cast_add,ih,sum_range_succ]

def arrangement (i j k : Index n) : Fin 3 → Index n := ![i,j,k]
def box (n : ℕ) : (Index n × Index n × Index n) ≃ (Fin 3 → Index n) where
  toFun x := arrangement x.1 x.2.1 x.2.2
  invFun y := (y 0,y 1,y 2)
  left_inv _ := rfl
  right_inv y := by
    funext t
    rcases show t=0 ∨ t=1 ∨ t=2 by omega with h|h|h <;> rw [h] <;> rfl

theorem vector_eq :
    beads n (Beads.lengths ⟨a,b,c⟩) (arrangement i j k) = base (disp a b c i j k) := by
  unfold beads
  apply congrArg base
  funext x
  rw [displacement,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [arrangement,Beads.lengths,add_assoc]

theorem all_terms (h : a+b+c=n) :
    labelled n (Beads.lengths ⟨a,b,c⟩) =
      ∑ i : Index n, ∑ j : Index n, ∑ k : Index n, (fast a b c i j k : ℝ) := by
  unfold labelled
  have hb := Fintype.sum_equiv (box n)
    (fun x => quotient (beads n (Beads.lengths ⟨a,b,c⟩) (box n x)))
    (fun u => quotient (beads n (Beads.lengths ⟨a,b,c⟩) u))
    (fun _ => rfl)
  refine Eq.trans ?_ (Eq.trans hb.symm ?_)
  · apply Finset.sum_congr
    · exact congrArg (fun f : Fintype (Fin 3 → Index n) => @Finset.univ _ f)
        (Subsingleton.elim _ _)
    intro u _; rfl
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  change quotient (beads n (Beads.lengths ⟨a,b,c⟩) (arrangement i j k)) = _
  rw [vector_eq,fast_eq a b c i j k h]

theorem evaluate (ht : Scan.Admissible n 0 2 ⟨a,b,c⟩) :
    (Scan.score n ⟨a,b,c⟩:ℤ) = total a b c (n+1) := by
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_natCast,triple ht,all_terms _ _ _ ht.2.2.2.2,total]
  simp_rw [addUp_eq]

end Reversals.Fast
