import Bicolor.Stitch
/-! Arbitrary port classes. Terminal signs are separate from port classes.
Every edge occurrence is one whole fragment and has two distinct ends. -/
namespace Bicolor.Many
open Routing
set_option maxHeartbeats 1000000

inductive End (α : Type)
  | pin (color : α) (side : Bool)
  | tip (positive : Bool)
  deriving DecidableEq, Repr
open End
abbrev Link (α : Type) := End α × End α
abbrev Net (α : Type) := List (Link α)
abbrev Node (α : Type) := Sum α Bool
variable {α : Type} {l r g h t : Net α} {x y z : End α} {a b : Link α}

def node : End α → Node α
  | pin i _ => .inl i
  | tip b => .inr b

def bit (b : Bool) : Int := if b then 1 else 0
def nTip : End α → Int | tip _ => 1 | _ => 0
def ends (e : Link α) := nTip e.1+nTip e.2
def T (g : Net α) := total ends g
noncomputable def side (i : α) (b : Bool) (x : End α) : Int := by
  classical
  exact if x=pin i b then 1 else if x=pin i (!b) then -1 else 0
noncomputable def count (i : α) (b : Bool) (e : Link α) := side i b e.1 + side i b e.2
def Legal (g : Net α) := ∀ i b, total (count i b) g=0
def step (f : Node α → Bool) (e : Link α) := bit (f (node e.1))-bit (f (node e.2))
def cross (f : Node α → Bool) (e : Link α) := if f (node e.1)=f (node e.2) then (0:Int) else 1
def cap (g : Net α) (f : Node α → Bool) := total (cross f) g
def net (g : Net α) (f : Node α → Bool) := total (step f) g
def IsCut (f : Node α → Bool) := f (.inr true)=true ∧ f (.inr false)=false
def Conserves (g : Net α) (k : Int) := ∀ f, net g f=k*(bit (f (.inr true))-bit (f (.inr false)))
def high : Node α → Bool | .inr true => true | _ => false

/-- Reorder and independently reverse fragments, retaining multiplicities. -/
inductive Mix : Net α → Net α → Prop where
  | nil : Mix [] []
  | cons {a b : Link α} {g h z} :
      (a=b ∨ a.swap=b) → Mix g h → z.Perm (b::h) → Mix (a::g) z

theorem Mix.refl (g : Net α) : Mix g g := by
  induction g with
  | nil => exact .nil
  | cons e r ih => exact .cons (.inl rfl) ih (.refl _)

theorem Mix.len (p : Mix g h) : g.length=h.length := by
  induction p with
  | nil => rfl
  | cons _ _ pe ih => rw [pe.length_eq];simp [ih]

theorem Mix.right (p : Mix g h) (e : h.Perm t) : Mix g t := by
  cases p with
  | nil => rw [List.Perm.eq_nil e.symm];exact .nil
  | cons h q f => exact .cons h q (e.symm.trans f)

theorem Mix.left (p : Mix g h) (e : g.Perm t) : Mix t h := by
  induction e generalizing h with
  | nil => exact p
  | cons _ _ ih =>
    cases p with
    | cons a q v => exact .cons a (ih q) v
  | swap =>
    cases p with
    | cons a q v =>
      cases q with
      | cons b s w =>
        exact .cons b (.cons a s (.refl _)) ((v.trans (w.cons _)).trans (.swap _ _ _))
  | trans _ _ i j => exact j (i p)

theorem Mix.trans (p : Mix g h) (q : Mix h t) : Mix g t := by
  induction p generalizing t with
  | nil => exact q
  | cons a _ pe ih =>
    cases q.left pe with
    | cons b w l =>
      refine .cons ?_ (ih w) l
      rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp

theorem Mix.symm (p : Mix g h) : Mix h g := by
  induction p with
  | nil => exact .nil
  | cons a _ e ih =>
    apply Mix.left _ e.symm
    refine .cons ?_ ih (.refl _)
    rcases a with rfl|rfl <;> simp

theorem Mix.keep (p : Mix g h) (e : Link α) : Mix (e::g) (e::h) :=
  .cons (.inl rfl) p (.refl _)
theorem Mix.turn (p : Mix g h) (x y : End α) : Mix ((x,y)::g) ((y,x)::h) :=
  .cons (.inr rfl) p (.refl _)
theorem Mix.weight (p : Mix g h) (f : Link α → Int) (k : ∀ e,f e=f e.swap) :
    total f g=total f h := by
  induction p with
  | nil => rfl
  | cons a _ e ih =>
    rw [total_perm _ e,total,total,ih]
    rcases a with rfl|rfl
    · rfl
    · rw [←k]
theorem Mix.legal (p : Mix g h) (q : Legal g) : Legal h :=
  fun i b => (p.weight (count i b) (by intro e;simp [count,Int.add_comm])).symm.trans (q i b)
theorem Mix.tips (p : Mix g h) : T g=T h :=
  p.weight ends (by intro e;simp [ends,Int.add_comm])
theorem Mix.capacity (p : Mix g h) (f) : cap g f=cap h f :=
  p.weight _ (by intro e;simp [cross,eq_comm])

theorem side_opp (i : α) (d : Bool) (u : α) (b : Bool) :
    side i d (pin u b)+side i d (pin u (!b))=0 := by
  by_cases h : u=i <;> cases b <;> cases d <;> simp [side,h]
theorem side_value (i : α) (b : Bool) : side i b (pin i b)=1 := by simp [side]
theorem side_tip (i : α) (b t : Bool) : side i b (tip t)=0 := by simp [side]
theorem side_nonneg (i : α) (b : Bool) (a : End α) (h : a≠pin i (!b)) :
    0≤side i b a := by simp [side,h];split <;> omega

theorem Legal.close {i : α} {b : Bool} (p : Legal ((pin i b,pin i (!b))::g)) : Legal g := by
  intro c d
  specialize p c d
  rwa [total,count,side_opp,Int.zero_add] at p
theorem Legal.join {i : α} {b : Bool}
    (p : Legal ((x,pin i b)::(pin i (!b),y)::g)) : Legal ((x,y)::g) := by
  intro c d
  specialize p c d
  have := side_opp c d i b
  simp only [total,count] at p ⊢;omega
theorem Legal.tip {a b : Bool} (p : Legal ((End.tip a,End.tip b)::g)) : Legal g := by
  intro c d
  simpa [count,total,side_tip] using p c d
end Bicolor.Many
