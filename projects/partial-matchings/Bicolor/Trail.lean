import Bicolor.Unique
import Bicolor.Labels
namespace Bicolor.Raw
open Routing
set_option maxHeartbeats 1400000

inductive Tip
  | pin (side color : Bool)
  | free (color : Bool)
  deriving Repr, DecidableEq
open Tip

inductive K
  | bar (side : Bool) (m : Nat)
  | loop (side color : Bool) (m : Nat)
  | tail (side color : Bool) (n : Nat)
  deriving Repr, DecidableEq
open K
def shade (c : Bool) (n : Nat) : Bool := if n%2=0 then c else !c
def K.L : K → Tip
  | bar s _ => pin s true
  | loop s c _ | tail s c _ => pin s c
def K.R : K → Tip
  | bar s _ => pin s false
  | loop s c _ => pin s c
  | tail _ c n => free (shade c n)
def K.len : K → Nat
  | bar _ m => 2*m
  | loop _ _ m => 2*m+1
  | tail _ _ n => n
def mass (l : List K) := total (fun k => (k.len:Int)+1) l
def Touch (l : List K) (c : Bool) :=
  ∃ k ∈ l, ∃ s, k.L=pin s c ∨ k.R=pin s c

/-- An unoriented trail. Every joint consumes two actual opposite-side
    sockets of equal color. Order in the inventory is immaterial. -/
inductive Trail : List K → Tip → Tip → Prop where
  | leaf (k) : Trail [k] k.L k.R
  | inv (k) : Trail [k] k.R k.L
  | cat {a b s c l r} : Trail l a (pin s c) → Trail r (pin (!s) c) b → Trail (l++r) a b
  | perm {l r : List K} {a b} : l.Perm r → Trail l a b → Trail r a b

variable {l r : List K} {a b : Tip} {s c d : Bool}
theorem Trail.flip (h : Trail l a b) : Trail l b a := by
  induction h with
  | leaf k => exact .inv k
  | inv k => exact .leaf k
  | @cat a b s c l r _ _ ih jh =>
    exact .perm List.perm_append_comm (.cat jh (by simpa using ih))
  | perm pe _ ih => exact .perm pe ih

theorem touch_append : Touch (l++r) c ↔ Touch l c ∨ Touch r c := by
  simp only [Touch,List.mem_append]
  constructor
  · rintro ⟨k,u,v⟩
    rcases u with u|u
    · exact .inl ⟨_,u,v⟩
    · exact .inr ⟨_,u,v⟩
  · rintro (⟨k,u,v⟩|⟨k,u,v⟩)
    · exact ⟨k,.inl u,v⟩
    · exact ⟨k,.inr u,v⟩

def SplitAt (l : List K) (a b : Tip) (c : Bool) :=
  ∃ x y s, l.Perm (x++y) ∧ Trail x a (pin s c) ∧ Trail y (pin (!s) c) b
def Expose (l : List K) (a b : Tip) (c : Bool) :=
  (∃ s, a=pin s c) ∨ (∃ s, b=pin s c) ∨ SplitAt l a b c

theorem Trail.expose (h : Trail l a b) (e : Touch l d) : Expose l a b d := by
  induction h with
  | leaf k =>
    obtain ⟨w,u,s,v⟩ := e
    obtain rfl := List.mem_singleton.mp u
    rcases v with v|v
    · exact .inl ⟨_,v⟩
    · exact .inr (.inl ⟨_,v⟩)
  | inv k =>
    obtain ⟨w,u,s,v⟩ := e
    obtain rfl := List.mem_singleton.mp u
    rcases v with v|v
    · exact .inr (.inl ⟨_,v⟩)
    · exact .inl ⟨_,v⟩
  | perm p _ ih =>
    obtain ⟨k,w,t⟩ := e
    rcases ih ⟨_,p.mem_iff.mpr w,t⟩ with u|u|⟨x,y,s,z,g,q⟩
    · exact .inl u
    · exact .inr (.inl u)
    · exact .inr (.inr ⟨x,y,s,p.symm.trans z,g,q⟩)
  | @cat a b s c l r p q ih jh =>
    rcases touch_append.mp e with e|e
    · rcases ih e with u|⟨t,z⟩|⟨x,y,t,u,v,w⟩
      · exact .inl u
      · cases z; exact .inr (.inr ⟨_,_,_,.refl _,p,q⟩)
      · exact .inr (.inr ⟨x,y++r,t,by rw [←List.append_assoc]; exact u.append_right _,v,.cat w q⟩)
    · rcases jh e with ⟨t,z⟩|u|⟨x,y,t,u,v,w⟩
      · cases z; exact .inr (.inr ⟨_,_,_,.refl _,p,q⟩)
      · exact .inr (.inl u)
      · exact .inr (.inr ⟨l++x,y,t,by rw [List.append_assoc]; exact u.append_left _,.cat p v,w⟩)

def Circle (l : List K) := ∃ s c, Trail l (pin s c) (pin (!s) c)

theorem Circle.openAt (p : Circle l) (h : Touch l c) (side : Bool) :
    Trail l (pin side c) (pin (!side) c) := by
  have re (s : Bool) (q : Trail l (pin s c) (pin (!s) c)) :
      Trail l (pin side c) (pin (!side) c) := by
    by_cases e : side=s
    · rw [e]; exact q
    · have : side= !s := by cases side <;> cases s <;> simp_all
      rw [this,Bool.not_not]; exact q.flip
  obtain ⟨s,d,w⟩ := p
  rcases w.expose h with ⟨t,e⟩|⟨t,e⟩|⟨x,y,t,k,u,v⟩
  · cases e; exact re s w
  · cases e; exact re s w
  · apply re (!t)
    rw [Bool.not_not]
    exact .perm (List.perm_append_comm.trans k.symm) (.cat v (by simpa using u))

theorem Trail.insert (q : Trail r a b) (p : Circle l) (v : Touch l c) (w : Touch r c) :
    Trail (l++r) a b := by
  rcases q.expose w with ⟨t,rfl⟩|⟨t,rfl⟩|⟨x,y,t,e,u,h⟩
  · exact .cat (p.openAt v t) (by simpa using q)
  · exact .perm List.perm_append_comm (.cat q (by simpa using p.openAt v (!t)))
  · have z : (x++l++y).Perm (l++r) := by
      refine (List.perm_append_comm.append_right _).trans ?_
      rw [List.append_assoc]; exact e.symm.append_left _
    exact .perm z (.cat (.cat u (p.openAt v (!t))) (by simpa using h))

def value (l : List K) := if mass l=2 then (-6:Int) else if mass l=4 then -2 else 2
def ov (a b : Bool) : Int := if a=b then 1 else 0
inductive Packing : List K → Int → Prop where
  | nil : Packing [] 0
  | path {l a b} : Trail l (free a) (free b) → Packing l (ov a b)
  | ring {l} : Circle l → Packing l (value l)
  | add {l r i j} : Packing l i → Packing r j → Packing (l++r) (i+j)
  | perm {l r : List K} {i} : l.Perm r → Packing l i → Packing r i

theorem mass_perm (p : l.Perm r) : mass l=mass r := total_perm _ p
theorem mass_cat : mass (l++r)=mass l+mass r := total_append _ _ _
end Bicolor.Raw
