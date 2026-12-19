import Phase.Fixed

/-! The actual four statistics. These are independent of search order and
of the price of the previously fixed part. Volume follows Raw.Report. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (ov tiny fours)


structure Score where
  k : Int
  v : Int
  u : Int
  l : Int
  deriving DecidableEq, Repr

namespace Score
instance : Zero Score := ⟨⟨0,0,0,0⟩⟩
instance : Add Score := ⟨fun x y => ⟨x.k+y.k,x.v+y.v,x.u+y.u,x.l+y.l⟩⟩
@[simp] theorem add_k (x y : Score) : (x+y).k=x.k+y.k := rfl
@[simp] theorem add_v (x y : Score) : (x+y).v=x.v+y.v := rfl
@[simp] theorem add_u (x y : Score) : (x+y).u=x.u+y.u := rfl
@[simp] theorem add_l (x y : Score) : (x+y).l=x.l+y.l := rfl
@[simp] theorem zero_add (x : Score) : 0+x=x := by
  cases x;change Score.mk (0+_) (0+_) (0+_) (0+_) = _;simp
@[simp] theorem add_zero (x : Score) : x+0=x := by
  cases x;change Score.mk (_+0) (_+0) (_+0) (_+0) = _;simp
@[ext] theorem ext {x y : Score} (k : x.k=y.k) (v : x.v=y.v) (u : x.u=y.u) (l : x.l=y.l) :
    x=y := by cases x;cases y;simp_all
def charge (x : Score) := -6*x.k-2*x.v+x.u+2*x.l
theorem add (x y : Score) : (x+y).charge=x.charge+y.charge := by simp [charge];omega
def short (k v : Int) : Score := ⟨k,v,0,0⟩
def rest (u l : Int) : Score := ⟨0,0,u,l⟩
def circle (w : Int) := if w=2 then short 1 0 else if w=4 then short 0 1 else rest 0 1
theorem tariff (l : List Tile) : (circle (mass l)).charge=value l := by
  unfold circle value
  repeat' split
  all_goals decide
end Score

def report (z : State) : Score := ⟨total tiny z,total square z,total oddP z,total big z⟩
theorem report_append (a b : State) : report (a++b)=report a+report b := by
  apply Score.ext <;> simp [report,total_append]

inductive Trace : List Tile → Score → Prop where
  | nil : Trace [] 0
  | line {l a b} : Trail l (free a) (free b) → Trace l (.rest (ov a b) 0)
  | ring {l} : Circle l → Trace l (.circle (mass l))
  | add {l r x y} : Trace l x → Trace r y → Trace (l++r) (x+y)
  | perm {l r : List Tile} {x} : l.Perm r → Trace l x → Trace r x

variable {l r : List Tile} {a : State} {x y : Score} {d : D}

theorem Shape.trace (h : Shape l a) : Trace l (report a) := by
  induction h with
  | nil => exact .nil
  | line tr _ e =>
    simp [report,tiny,oddP,big,square,total,e]
    exact .line tr
  | @cycle l k tr e =>
    have eq : report [.C k]=Score.circle (mass l) := by
      rw [e]
      match k with
      | 0 | 1 => rfl
      | n+2 =>
        rw [Score.circle,if_neg (by omega),if_neg (by omega)]
        rfl
    rw [eq];exact .ring tr
  | plus _ _ ih jh => rw [report_append];exact .add ih jh
  | perm h _ ih => exact .perm h ih

/-- Every trace can be read with actual lengths on the given sockets. -/
theorem Trace.toShape (h : Trace l x) (p : Source l d) :
    ∃ a, Shape l a ∧ report a=x := by
  induction h generalizing d with
  | nil => exact ⟨[],.nil,rfl⟩
  | line tr =>
    obtain ⟨a,_,b⟩ := tr.realize p
    obtain ⟨i,j,n,g,t,u,v,w,_⟩ := b
    have z := t.parity
    simp only [agrees] at u v
    subst_vars
    have f : (n:Int)%2 = ov (!i.c) (!j.c) := by
      unfold ov
      cases m : i.c <;> cases k : j.c <;> simp [m,k] at z ⊢ <;> omega
    exact ⟨_,.line tr w f,by simp [report,tiny,oddP,big,square,total,f,Score.rest]⟩
  | @ring l h =>
    obtain ⟨s,c,tr⟩ := h
    obtain ⟨a,_,b⟩ := tr.realize p
    obtain ⟨i,j,n,g,t,u,v,w,_⟩ := b
    have z := t.parity
    rw [if_pos (show i.c=j.c from Eq.trans u (Eq.symm v))] at z
    have k : mass l=2*((n/2:Nat):Int)+2 := by omega
    refine ⟨_,.cycle ⟨_,_,tr⟩ k,?_⟩
    rw [k]
    generalize n/2=m
    match m with
    | 0 | 1 => rfl
    | v+2 =>
      rw [Score.circle,if_neg (by omega),if_neg (by omega)]
      rfl
  | add _ _ ih jh =>
    obtain ⟨_,_,_,u,v⟩ := p.split
    obtain ⟨_,k,f⟩ := ih u
    obtain ⟨_,m,g⟩ := jh v
    exact ⟨_,.plus k m,by rw [report_append,f,g]⟩
  | perm pe _ ih =>
    obtain ⟨_,t,k⟩ := ih (p.perm pe.symm)
    exact ⟨_,.perm pe t,k⟩

theorem Shape.volume {l a d} (p : Shape l a) (s : Source l d) :
    3*(xorSize a+2*total tiny a)=d.w := by
  induction p generalizing d with
  | nil => rw [s.empty rfl]; rfl
  | @line l u v n tr e _ =>
    obtain ⟨t,h,x,y,m,g,_,_,_,_,rfl⟩ := tr.realize s
    rw [h.weight]
    simp [xorSize,total,edges,tiny,tag,solid]
    omega
  | @cycle l k tr e =>
    obtain ⟨side,c,p⟩ := tr
    obtain ⟨t,h,x,y,m,g,_,_,_,_,rfl⟩ := p.realize s
    rw [h.weight]
    cases side <;> cases k <;> simp [xorSize,total,edges,tiny,tag,post,solid] <;> omega
  | plus _ _ ih jh =>
    obtain ⟨_,_,rfl,u,v⟩ := s.split
    specialize ih u
    specialize jh v
    unfold xorSize at *
    rw [total_append,total_append,dw];omega
  | perm pe _ ih => exact ih (s.perm pe.symm)


def unassigned (l : List Tile) := quota l true true+quota l true false
def oddBefore (l : List Tile) := total (fun k => (k.len:Int)%2) l

theorem Source.price (p : Source l d) :
    d.w=2*phi (l.map (fun k => Part.P k.len))+3*unassigned l-oddBefore l := by
  have wt (x : S) (a : Tip) :
      (tag x a).w=3*(site a true true+site a true false) := by
    cases a with
    | free => rfl
    | pin s c => cases s <;> cases c <;> rfl
  induction p with
  | nil => rfl
  | @atom k a u =>
    obtain ⟨x,y,n,g,_,_,_,e,rfl⟩ := u
    simp [mass,total] at e
    simp only [dw,wt,solid,phi,unassigned,quota,sockets,oddBefore,List.map_cons,List.map_nil,
      total,Edits.price]
    omega
  | add _ _ ih jh =>
    simp only [phi,oddBefore,unassigned,quota,List.map_append,total_append,dw] at *
    omega

theorem Shape.price (t : Shape l a) (p : Source l d) :
    2*phi a=d.w+(report a).charge := by
  have v := t.volume p
  have w := bill a
  simp only [report,Score.charge]
  omega

variable {p : Raw.Problem} {w : Locked p} (b : Data w)
theorem Data.bill {z} (s : Shape b.tiles z) :
    2*phi (b.frozen++z) = 2*b.Df + 3*unassigned b.tiles - oddBefore b.tiles + (report z).charge := by
  have h := s.price b.origin
  have v := b.origin.price
  simp only [Data.Df,Data.orphan,phi,total_append] at *
  omega

theorem Data.N : unassigned b.tiles=w.freeCount := by
  have h := (b.origin.identify (s:=true) (xs:=w.left) (fun i => by rw [b.left])).2
  rw [unassigned,←h true,←h false,Locked.freeCount]
  generalize w.left=xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases k : a.c <;> simp [Raw.countNames,total,k] at ih ⊢ <;> omega

end Bicolor.Phase
