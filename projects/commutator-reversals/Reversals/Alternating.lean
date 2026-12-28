import Reversals.Fast

/-! # Vanishing of an entire sum after a collision in a prefix

The remaining labels must still be summed over all starts. Their sum is
alternating even though one completed assignment need not vanish.
-/

noncomputable section
namespace Reversals.Fast
open Finset Alt Beads Equiv
set_option maxHeartbeats 1600000

variable {n : ℕ}

def move (p : Vec (n+1)) (a : ℕ) (i : Index n) : Vec (n+1) :=
  fun x => p x + if i=x then a else 0
def lift (a : ℕ) (f : Vec (n+1) → ℝ) (p : Vec (n+1)) :=
  ∑ i, f (move p a i)
def Alternates (f : Vec (n+1) → ℝ) :=
  ∀ (p : Vec (n+1)) (σ : G (n+1)), f (p ∘ σ) = eps σ * f p

theorem quotient_alt : Alternates (n:=n) quotient := by
  intro p σ
  have hf : facts (p ∘ σ) = facts p := Equiv.prod_comp σ (fun i => ((p i).factorial:ℝ))
  rw [quotient,permute_vand,hf,quotient]
  rcases eps_cases σ with h|h <;> simp [h,div_neg_eq_neg_div]

theorem lift_alt {f : Vec (n+1) → ℝ} (hf : Alternates f) (a : ℕ) :
    Alternates (lift a f) := by
  intro p σ
  rw [lift,lift,mul_sum]
  apply Fintype.sum_equiv σ
  intro i
  have he : move (p ∘ σ) a i = move p a (σ i) ∘ σ := by
    funext j
    simp [move]
  rw [he,hf]

theorem kills {f : Vec (n+1) → ℝ} (hf : Alternates f) {p : Vec (n+1)}
    {i j : Index n} (hn : i ≠ j) (he : p i = p j) : f p = 0 := by
  have hw : p ∘ swap i j = p := by
    funext x
    by_cases hi : x=i
    · subst x; simp [he]
    by_cases hj : x=j
    · subst x; simp [he]
    simp [swap_apply_of_ne_of_ne hi hj]
  have e := hf p (swap i j)
  have hs : eps (swap i j) = -1 := by simpa using eps_swap 1 hn
  rw [hw,hs] at e
  linarith

def stair (n : ℕ) : Vec (n+1) := fun x => n-x.val

theorem first_kill {a : ℕ} (ha : 0 < a) (b c : ℕ) {i : Index n} (hi : a ≤ i.val) :
    lift b (lift c quotient) (move (stair n) a i) = 0 := by
  let j : Index n := ⟨i.val-a,by omega⟩
  have he : i ≠ j := by
    intro h
    have hh : i.val=j.val := congrArg Fin.val h
    dsimp [j] at hh
    omega
  apply kills (lift_alt (lift_alt quotient_alt c) b) he
  simp only [move,stair,if_pos rfl,if_neg he]
  dsimp [j]; omega

theorem second_kill {b : ℕ} (hb : 0 < b) (a c : ℕ) {i j : Index n}
    (h : ¬ (j.val = i.val ∨ j.val < b ∨ j.val = b+i.val)) :
    lift c quotient (move (move (stair n) a i) b j) = 0 := by
  let k : Index n := ⟨j.val-b,by omega⟩
  have hv : k.val = j.val-b := rfl
  have h1 : i ≠ j := fun he => h (Or.inl (congrArg Fin.val he.symm))
  have h2 : i ≠ k := by intro e; have := congrArg Fin.val e; omega
  have h3 : j ≠ k := by intro e; have := congrArg Fin.val e; omega
  apply kills (lift_alt quotient_alt c) h3
  simp only [move,stair,if_pos rfl,if_neg h1,if_neg h2,if_neg h3,↓reduceIte]
  omega

theorem three_moves (a b c : ℕ) (i j k : Index n) :
    move (move (move (stair n) a i) b j) c k = base (disp a b c i j k) := by
  funext x
  simp only [move,stair,base,Fin.val_rev,displacement]
  omega

theorem after_two {a b c : ℕ} (h : a+b+c=n) (i j : Index n) :
    lift c quotient (move (move (stair n) a i) b j) =
      (addUp (fast a b c i j) (n+1) : ℝ) := by
  rw [lift,addUp_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [three_moves,fast_eq a b c i j k h]

theorem assign {a b c : ℕ} (h : a+b+c=n) :
    labelled n (Beads.lengths ⟨a,b,c⟩) = lift a (lift b (lift c quotient)) (stair n) := by
  rw [all_terms a b c h]
  unfold lift
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [three_moves,fast_eq a b c i j k h]

end Reversals.Fast
end
