import Bicolor.Correspondence
import Bicolor.Examples
namespace Bicolor.Raw
set_option maxHeartbeats 2200000

theorem dots_count (l : List Nat) (x : S) : (dots l).deg x=l.count x.id := by
  rcases x with ⟨c,i⟩
  induction l with
  | nil => rfl
  | cons a l ih => cases c <;> simp [dots,List.count_cons,ih,Nat.add_comm]

theorem nodup_count (l : List Nat) (n : l.Nodup) (a : Nat) : l.count a ≤ 1 := by
  induction l with
  | nil => simp
  | cons j r ih =>
    obtain ⟨h,t⟩ := List.nodup_cons.mp n
    by_cases e : j=a
    · subst j; simp [List.count_eq_zero_of_not_mem h]
    · simpa [List.count_cons,e] using ih t

theorem separate_of_nodup (f g : Input) (u : (f.vertices++g.vertices).Nodup) : Separate f g := by
  intro x
  rw [deg_add,dots_count,dots_count,←List.count_append]
  exact nodup_count _ u _

namespace Eight
def red (i : Nat) : S := ⟨true,i⟩
def blue (i : Nat) : S := ⟨false,i⟩
noncomputable def face (a b c d : Nat) : Input where
  vertices := [a,b,c,d]
  inside := [⟨true,a,b⟩,⟨false,b,c⟩]
  loose := [red c,blue a,red d,blue d]
  selected := fun _ => true
  cover := by simp [slots,Edge.posts,Edge.atSide,holes,dots,red,blue];ac_rfl

noncomputable def p : Problem where
  f := face 1 2 3 4
  g := face 5 6 7 8
  distinct := separate_of_nodup _ _ (by decide)
  balanced := by intro c; cases c <;> decide

theorem segment (a b c : Nat) :
    P (blue a) (red c) 2 (E (red a) (red b)+E (blue b) (blue c)) := by
  have z := ((P.pt (blue a)).cat (P.pt (red b)) rfl).cat (P.pt (blue c)) rfl
  simpa [S.rev,red,blue] using z

theorem face_report (a b c d : Nat) (s : Bool) :
    ∃ v : Sheet (face a b c d) s, v.fee0=3 ∧ v.pieces.keys=[K.bar s 1,K.bar s 0] := by
  have a1 := (segment a b c).flip
  have a0 : P (red d) (blue d) 0 0 := P.pt (red d)
  let u := Extract.straight (s:=s) (n:=1) (m:=(face a b c d).selected) a1 rfl rfl rfl rfl
  let v := Extract.straight (s:=s) (n:=0) (m:=(face a b c d).selected) a0 rfl rfl rfl rfl
  have h : path (red c) (blue a) (E (red a) (red b)+E (blue b) (blue c))+
        path (red d) (blue d) 0=(face a b c d).graph := by
    simp [face,Input.graph,path,bonds,Edge.edge,Edge.atSide,holes,red,blue];ac_rfl
  have castIt (g : G) (e : g=(face a b c d).graph) (f : F g 3)
      (w : Extract s (face a b c d).selected g 3)
      (eq : w.keys=[K.bar s 1,K.bar s 0]) :
      ∃ v : Sheet (face a b c d) s, v.fee0=3 ∧ v.pieces.keys=[K.bar s 1,K.bar s 0] := by
    subst g
    exact ⟨⟨_,f,w⟩,rfl,eq⟩
  exact castIt _ h ((F.opened a1).plus (.opened a0)) (u.append v) rfl

theorem evaluate : (study p).cut.value=10 := by
  obtain ⟨a,u,v⟩ := face_report 1 2 3 4 true
  obtain ⟨b,h,k⟩ := face_report 5 6 7 8 false
  let z : Analysis p := ⟨a,b⟩
  have w : z.cut.f=Bicolor.Examples.bothBridges ∧ z.cut.g=Bicolor.Examples.bothBridges ∧
      z.cut.D0=6 := by
    change sideFace a.pieces.keys true=_ ∧ sideFace b.pieces.keys false=_ ∧ a.fee0+b.fee0=6
    rw [v,k,u,h]
    decide
  have e : z.cut=Bicolor.Examples.first := by
    have aux (x : Cut) (e : x.f=Bicolor.Examples.bothBridges) (f : x.g=Bicolor.Examples.bothBridges)
        (d : x.D0=6) : x=Bicolor.Examples.first := by
      cases x; simp only at e f d;subst_vars;rfl
    exact aux _ w.1 w.2.1 w.2.2
  rw [independent (study p) z,e]
  decide

theorem optimum : Minimum (ExactCost p) id 10 := by rw [←evaluate];exact raw_exact _

def bridges (a b : Bool) : List Edge :=
  [⟨true,3,if a then 7 else 8⟩,⟨true,4,if a then 8 else 7⟩,
   ⟨false,1,if b then 5 else 8⟩,⟨false,4,if b then 8 else 5⟩]

theorem paired (a b) : Bij p.f p.g (bridges a b) := by
  unfold Bij
  cases a <;> cases b <;> constructor <;> decide

def next (s : S) (i : Nat) : S := ⟨!s.c,i⟩
noncomputable def walk (s : S) : List Nat → G
  | [] => 0
  | i::l => E s.rev (next s i)+walk (next s i) l
def lastS (s : S) : List Nat → S
  | [] => s.rev
  | i::l => lastS (next s i) l

theorem walking (s : S) (l : List Nat) : P s (lastS s l) l.length (walk s l) := by
  induction l generalizing s with
  | nil => exact .pt s
  | cons x l ih =>
    simpa [lastS,walk] using (P.pt s).cat (ih (next s x)) rfl

def costCell (a b : Bool) : Int := if a=b then 10 else 13
theorem cells (a b : Bool) : F (full p.f p.g (bridges a b)) (costCell a b) := by
  have a1 := F.closed (walking (blue 1) [2,3,7,6,5]) rfl
  have a2 := F.closed (walking (blue 4) [8]) rfl
  have b1 := F.closed (walking (blue 1) [2,3,7,6,5,4,8]) rfl
  have b2 := F.closed (walking (blue 1) [2,3,8,4,7,6,5]) rfl
  have c1 := F.closed (walking (blue 1) [2,3,8]) rfl
  have c2 := F.closed (walking (blue 4) [7,6,5]) rfl
  cases a <;> cases b
  case' false.false => refine (c1.plus c2).move ?_ rfl
  case' false.true => refine b2.move ?_ rfl
  case' true.false => refine b1.move ?_ rfl
  case' true.true => refine (a1.plus a2).move ?_ rfl
  all_goals simp [p,full,bridges,Input.core,face,bonds,holes,Edge.edge,Edge.atSide,walk,lastS,
    blue,red,next,S.rev,sym] <;> ac_rfl

theorem four_raw_minima (a b : Bool) :
    Minimum (Reaches (full p.f p.g (bridges a b))) id (costCell a b) :=
  (cells a b).exact ((paired a b).simple p.distinct)
end Eight
end Bicolor.Raw
