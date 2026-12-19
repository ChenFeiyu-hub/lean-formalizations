import Bicolor.Realization
namespace Bicolor
set_option maxHeartbeats 1400000

namespace Layers
/-- A family with every plateau width. -/
def panel (n : Nat) : Cut :=
  ⟨⟨0,n,0,0,0,0,0,n,0,0,n⟩,⟨n,0,0,0,0,0,0,n,0,0,n⟩,3*n,
    by simp [Face.reds,Face.m,Face.lR],by simp [Face.blues,Face.m,Face.lB]⟩

theorem panel_info (n : Nat) : (panel n).value=9*n ∧ (panel n).width=n ∧
    (panel n).j=n ∧ (panel n).k=0 := by
  let x := panel n
  have h : x.k=0 ∧ x.jf=n ∧ x.jg=0 ∧ x.hr=0 ∧ x.hb=0 ∧
      x.a=2*n ∧ x.b=2*n ∧ x.nR=2*n ∧ x.nB=2*n ∧ x.i=0 ∧ x.l=0 ∧
      x.f.m=n ∧ x.g.m=n ∧ x.r=4*n := by
    simp [x,panel,Cut.k,Cut.jf,Cut.jg,Cut.hr,Cut.hb,Cut.nR,Cut.nB,Cut.i,Cut.l,Cut.r,
      Cut.a,Cut.b,Cut.R,Cut.S,Cut.T,Cut.U,Face.reds,Face.blues,Face.m,Face.lR,Face.lB]
    all_goals omega
  obtain ⟨k,f,g,r,b,a,c,t,v,i,l,z,u,y⟩ := h
  change x.value=9*n ∧ x.width=n ∧ x.j=n ∧ x.k=0
  have d : x.D0=3*n := rfl
  have j : x.j=n := by rw [Cut.j,f,g,Int.add_zero]
  have m : x.m=0 := by rw [Cut.m,z,u,k,j];omega
  have cc : x.c=0 := by simp [Cut.c,m,i,l,circles,island]
  simp only [Cut.value,Cut.width,Cut.slack,Cut.threshold,Cut.connected,A,pos,Cut.h,
      k,d,j,m,cc,f,g,r,b,a,c,t,v,y]
  split <;> simp <;> omega

theorem arbitrary_width (n : Nat) (t : Int) (lo : 0≤t) (hi : t≤n) :
    ∃ y : Completion (panel n), y.cost=9*n ∧ y.s.j=n-t ∧ y.s.k=0 := by
  obtain ⟨v,w,j,k⟩ := panel_info n
  have h : Layer (panel n) ((panel n).regular t) := .inl ⟨t,lo,by omega,rfl⟩
  obtain ⟨y,c,z⟩ := h.attain
  exact ⟨y,z.trans v,by rw [c,regular_j,j],by rw [c];exact k⟩
end Layers

namespace Pins
open Edits

/-- The cycles/paths affected by closing missing forced segments. The
    decomposition into these cases is proved in the accompanying text. -/
inductive Remainder
  | path (n : Nat)
  | circle (k : Nat)
  | empty
  deriving DecidableEq
def P (n : Nat) := price (.P n)
def K (n : Nat) := if n=1 then (0:Int) else if n=2 then 5 else 3*(n:Int)+1
def saved (r s : Nat) (a : Remainder) : Int :=
  match a with
  | .path n => P (n+2*r+4*s)-P n-5*s
  | .circle k => K (k+1+r+2*s)-K (k+1)-5*s
  | .empty => K (r+2*s)-5*s

/-- Each component with at least two missed segments if fully
    consumed saves at least 3r+s except a 1+1 pair, which saves 5. -/
theorem component (r s : Nat) (a : Remainder) (h : a=.empty → 2≤r+s) :
    3*(r:Int)+s-(if a=.empty ∧ r=2 ∧ s=0 then 1 else 0) ≤ saved r s a := by
  classical
  cases a <;> simp [saved,P,K,price] at *
  all_goals repeat' split
  all_goals omega

inductive Batch : Nat → Nat → Int → Prop where
  | nil : Batch 0 0 0
  | cons {r s a R S d} : (a=.empty → 2≤r+s) → Batch R S d →
      Batch (r+R) (s+S) (saved r s a+d)

theorem joint {r s d} (p : Batch r s d) : ((5*(r:Int)+1)/2)+s≤d := by
  induction p with
  | nil => decide
  | @cons r s a R S d h _ ih =>
    have k := component r s a h
    split at k <;> omega
end Pins
end Bicolor
