import Bicolor.Route
namespace Bicolor.Many
open Routing End
set_option maxHeartbeats 1200000
def coloring (r b : Bool) : Node Bool → Bool
  | .inl true => r
  | .inl false => b
  | .inr t => t

def tailDiff (i : Bool) : Link Bool → Int
  | (pin j _,End.tip t) | (End.tip t,pin j _) => if i=j then (if t then 1 else -1) else 0
  | _ => 0
def bridge : Link Bool → Int
  | (pin i _,pin j _) => if i=j then 0 else 1
  | _ => 0
def sign (t : Bool) : Int := if t then 1 else -1
def active (g : Net Bool) := ∀ e ∈ g, ends e ≤ 1

theorem cut_scores (g : Net Bool) (w : active g) (r b : Bool) :
    T g - 2*cap g (coloring r b) =
    sign r * total (tailDiff true) g + sign b * total (tailDiff false) g -
    (if r=b then 0 else 2) * total bridge g := by
  have single (e : Link Bool) (u : ends e≤1) :
      ends e-2*cross (coloring r b) e =
      sign r*tailDiff true e + sign b*tailDiff false e - (if r=b then 0 else 2)*bridge e := by
    rcases e with ⟨x,y⟩
    cases x with
    | pin i s =>
      cases y with
      | pin j t =>
        cases i <;> cases j <;> cases r <;> cases b <;>
          simp [ends,nTip,cross,node,coloring,sign,bridge,tailDiff]
      | tip t =>
        cases i <;> cases t <;> cases r <;> cases b <;>
          simp [ends,nTip,cross,node,coloring,sign,bridge,tailDiff]
    | tip j =>
      cases y with
      | tip => simp [ends,nTip] at u
      | pin i s =>
        cases i <;> cases j <;> cases r <;> cases b <;>
          simp [ends,nTip,cross,node,coloring,sign,bridge,tailDiff]
  unfold T cap
  induction g with
  | nil => simp [total]
  | cons e g ih =>
    have z := single e (w e (.head _))
    specialize ih (fun a h => w a (.tail _ h))
    simp only [total,Int.mul_add]
    omega

theorem two_color {g : Net Bool} (p : Legal g) (w : active g) :
    Minimum (Achieves g) id
      (q (total (tailDiff true) g) (-total (tailDiff false) g) (total bridge g)) := by
  obtain ⟨u,f,h,c,t,k⟩ := odd_cut p
  have e : coloring (f (.inl true)) (f (.inl false))=f := by
    funext a
    rcases a with (_|_)|(_|_) <;> first | rfl | exact c.1.symm | exact c.2.symm
  have a := cut_scores g w (f (.inl true)) (f (.inl false))
  rw [e] at a
  have low (r b : Bool) : sign r * total (tailDiff true) g + sign b * total (tailDiff false) g -
      (if r=b then 0 else 2)*total bridge g ≤ 2*u := by
    rw [←cut_scores g w]
    have := t.1 (coloring r b) ⟨rfl,rfl⟩
    omega
  have l1 := low true true
  have l2 := low false true
  have l3 := low true false
  have l4 := low false false
  have m : 0 ≤ total bridge g := by
    clear p w e k a t h l1 l2 l3 l4 low
    induction g with
    | nil => simp [total]
    | cons e g ih =>
      have : 0 ≤ bridge e := by unfold bridge; split <;> first | omega | (split; all_goals omega)
      rw [total];omega
  have z : q (total (tailDiff true) g) (-total (tailDiff false) g) (total bridge g)=u := by
    unfold q q2 mag
    cases i : f (.inl true) <;> cases j : f (.inl false) <;>
      simp [i,j,sign] at a l1 l2 l3 l4 <;> omega
  rw [z];exact h
end Bicolor.Many
