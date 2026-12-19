import Bicolor.Cost
namespace Bicolor
namespace Routing
set_option maxHeartbeats 900000

/-- First bit is color (true = R). A start carries its own side.
    A finish carries the complement of its side. Equal junctions
    therefore mean equal colors and opposite sides. None is a terminal. -/
abbrev Pin := Bool × Bool
inductive Hue | red | blue | both deriving Repr, DecidableEq
open Hue

def Hue.r : Hue → Bool | blue => false | _ => true
def Hue.b : Hue → Bool | red => false | _ => true
def Hue.has (h : Hue) (c : Bool) := if c then h.r else h.b
def Hue.merge (h g : Hue) := if h = g then h else both
def Hue.meet (h g : Hue) := h.r && g.r || h.b && g.b

structure Arc where
  src : Option Pin
  dst : Option Pin
  hue : Hue
  first : Pin := (false,false)
  last : Pin := (false,false)
  deriving Repr, DecidableEq

structure Mark where
  hue : Hue
  free : Bool
  deriving Repr, DecidableEq

def Arc.ok (z : Arc) : Prop :=
  (∀ p, z.src = some p → z.hue.has p.1 = true) ∧
  (∀ p, z.dst = some p → z.hue.has p.1 = true)

def Arc.mark (z : Arc) : Mark := ⟨z.hue, z.src.isNone || z.dst.isNone⟩
def Arc.join (z w : Arc) : Arc := ⟨z.src, w.dst, z.hue.merge w.hue, z.first, w.last⟩
def Mark.join (z w : Mark) : Mark := ⟨z.hue.merge w.hue,z.free || w.free⟩

/-- Component information before or after gluing. -/
structure Foot where
  r : Bool
  b : Bool
  bridge : Bool
  tr : Bool
  tb : Bool
  deriving DecidableEq, Repr

def Foot.zero : Foot := ⟨false,false,false,false,false⟩
def Foot.plus (s t : Foot) : Foot :=
  ⟨s.r || t.r, s.b || t.b, s.bridge || t.bridge, s.tr || t.tr, s.tb || t.tb⟩
def Foot.need (s : Foot) : Int :=
  if s.bridge then (if s.tr || s.tb then 0 else 1)
  else (if s.r && !s.tr then 1 else 0) + (if s.b && !s.tb then 1 else 0)
def Mark.foot (x : Mark) : Foot :=
  ⟨x.hue.r,x.hue.b,decide (x.hue = both), x.free && x.hue.r,x.free && x.hue.b⟩

def footprints : List Mark → Foot
  | [] => Foot.zero
  | x::xs => x.foot.plus (footprints xs)

def cost : List Mark → Int
  | [] => 0
  | x::xs => (if x.free then 0 else 1) + cost xs

def Needs (xs : List Mark) := (footprints xs).need

theorem feet_perm {xs ys : List Mark} (h : xs.Perm ys) : footprints xs = footprints ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [footprints,ih]
  | swap => simp [footprints,Foot.plus,Bool.or_left_comm]
  | trans _ _ u v => exact u.trans v

theorem cost_perm {xs ys : List Mark} (h : xs.Perm ys) : cost xs = cost ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [cost,ih]
  | swap => simp [cost,Int.add_left_comm]
  | trans _ _ u v => exact u.trans v

/-- Joining at an actual common color does not change the number
    of closed color components. Checked on the finite support algebra. -/
private theorem join_need (x y : Mark) (s : Foot) (h : x.hue.meet y.hue = true) :
    (x.foot.plus (y.foot.plus s)).need = ((x.join y).foot.plus s).need := by
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  cases x <;> cases y <;> simp [Hue.meet,Hue.r,Hue.b] at h
  all_goals simp [Mark.foot,Mark.join,Hue.r,Hue.b,Hue.merge,Foot.plus,Foot.need,
                  Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

theorem needs_merge (x y : Mark) (xs : List Mark) (h : x.hue.meet y.hue = true) :
    Needs (x::y::xs) = Needs (x.join y::xs) := join_need x y _ h

/-- The splice is an explicit exchange of the two bonds at their
    common color. It is allowed only when one walk is a circuit. -/
inductive Splice : List Mark → List Mark → Prop where
  | stop (xs) : Splice xs xs
  | merge {xs ys x y tail} (p : xs.Perm (x::y::tail)) (h : x.free = false)
      (k : x.hue.meet y.hue = true)
      (next : Splice (x.join y::tail) ys) : Splice xs ys

def Separated (xs : List Mark) : Prop :=
  ∀ x y tail, xs.Perm (x::y::tail) → x.free = false → x.hue.meet y.hue ≠ true

theorem separate (xs : List Mark) : ∃ ys, Splice xs ys ∧ Separated ys := by
  classical
  by_cases ok : Separated xs
  · exact ⟨_,.stop _,ok⟩
  · unfold Separated at ok
    simp only [Classical.not_forall, not_imp, ne_eq, Classical.not_not] at ok
    obtain ⟨x,y,ts,p,h,k⟩ := ok
    have dec : (x.join y::ts).length < xs.length := by rw [p.length_eq]; simp
    obtain ⟨ys,w,done⟩ := separate (x.join y::ts)
    exact ⟨_,.merge p h k w,done⟩
termination_by xs.length

theorem splice_invariant {xs ys : List Mark} (f : Splice xs ys) :
    Needs xs = Needs ys ∧ cost ys ≤ cost xs := by
  induction f with
  | stop => exact ⟨rfl,Int.le_refl _⟩
  | @merge xs ys x y tail p h k _ ih =>
    have H : Needs xs = Needs (x::y::tail) := congrArg Foot.need (feet_perm p)
    rw [H,needs_merge x y tail k,cost_perm p]
    simp [cost,Mark.join,h] at ih ⊢
    exact ⟨ih.1,by omega⟩

theorem separated_tail {x : Mark} {xs : List Mark} (s : Separated (x::xs)) : Separated xs := by
  intro y z t p h k
  exact s y z (x::t) ((p.cons x).trans
    ((List.Perm.swap y x _).trans ((List.Perm.swap z x t).cons y))) h k

theorem separated_head {x : Mark} {xs : List Mark} (s : Separated (x::xs))
    (h : x.free = false) (y : Mark) (hy : y ∈ xs) : x.hue.meet y.hue = false := by
  have := s x y _ ((List.perm_cons_erase hy).cons x) h
  exact Bool.eq_false_iff.mpr this

theorem detached_cost {x : Mark} {xs : List Mark}
    (hx : x.free = false) (h : ∀ y ∈ xs, x.hue.meet y.hue = false) :
    Needs (x::xs) = 1 + Needs xs := by
  have absent : (x.hue.r → (footprints xs).r = false ∧ (footprints xs).tr = false) ∧
      (x.hue.b → (footprints xs).b = false ∧ (footprints xs).tb = false) ∧
      (footprints xs).bridge = false := by
    induction xs with
    | nil => simp [footprints,Foot.zero]
    | cons y ys ih =>
      have e := h y (by simp)
      specialize ih (fun z hz => h z (by simp [hz]))
      rcases x with ⟨a,b⟩
      rcases y with ⟨d,f⟩
      cases a <;> cases d <;> simp [Hue.meet,Hue.r,Hue.b] at e
      all_goals simp [Hue.r,Hue.b] at ih
      all_goals simp [footprints,Foot.plus,Mark.foot,Hue.r,Hue.b,ih]
  rcases x with ⟨a,b⟩
  change b = false at hx
  subst b
  cases a <;> simp [Hue.r,Hue.b] at absent
  all_goals simp [Needs,footprints,Foot.need,Foot.plus,Mark.foot,Hue.r,Hue.b,absent]
  all_goals omega

theorem all_open {xs : List Mark} (h : ∀ y ∈ xs, y.free = true) : Needs xs = 0 ∧ cost xs = 0 := by
  have e : (footprints xs).tr = (footprints xs).r ∧ (footprints xs).tb = (footprints xs).b ∧
      ((footprints xs).bridge → (footprints xs).r) ∧ cost xs = 0 := by
    induction xs with
    | nil => simp [footprints,Foot.zero,cost]
    | cons x xs ih =>
      have f := h x (by simp)
      specialize ih (fun y hy => h y (by simp [hy]))
      rcases x with ⟨a,b⟩
      change b = true at f
      subst b
      cases a <;> simp [footprints,Foot.plus,Mark.foot,Hue.r,Hue.b,cost,ih]
      exact ih.2.2.1
  rcases e with ⟨e1,e2,e3,e4⟩
  refine ⟨?_,e4⟩
  unfold Needs Foot.need
  rw [e1,e2]
  split <;> simp_all

theorem separated_eq {xs : List Mark} (s : Separated xs) : Needs xs = cost xs := by
  classical
  by_cases h : ∀ x ∈ xs, x.free = true
  · exact (all_open h).1.trans (all_open h).2.symm
  · simp only [Classical.not_forall,not_imp,Bool.not_eq_true] at h
    obtain ⟨x,hx,hf⟩ := h
    have p := List.perm_cons_erase hx
    have h' : Separated (x::xs.erase x) := fun y z t q => s y z t (p.trans q)
    have dec : (xs.erase x).length < xs.length := by have := p.length_eq; simp at this; omega
    have rec := separated_eq (separated_tail h')
    rw [show Needs xs = Needs (x::xs.erase x) from congrArg Foot.need (feet_perm p),
      cost_perm p, detached_cost hf (separated_head h' hf), rec]
    simp [cost,hf]
termination_by xs.length

theorem circle_minimum (xs : List Mark) :
    Needs xs ≤ cost xs ∧ ∃ ys, Splice xs ys ∧ cost ys = Needs xs := by
  obtain ⟨ys,p,h⟩ := separate xs
  have v := splice_invariant p
  have e := separated_eq h
  exact ⟨by omega,ys,p,by omega⟩

end Routing
end Bicolor
