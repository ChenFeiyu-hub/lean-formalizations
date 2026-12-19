import Bicolor.Consequences
import Bicolor.Two

/-! The joins in Bicolor.Raw.Trail and Raw.Boundary are specialized here
to paths after arbitrary pins, retaining the original physical graph D.
Every socket of a crossing fragment still has its own side. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Raw (shade ov)

/-- A skew bridge has positive even length. An across loop is stored F first.
For the latter, indices 0 and 1 will demand direct closure. -/
inductive Tile
  | plain (k : Raw.K)
  | skew (redSide : Bool) (index : Nat)
  | across (color : Bool) (index : Nat)
  deriving Repr, DecidableEq
open Tile

def Tile.L : Tile → Tip
  | plain k => k.L
  | skew s _ => pin s true
  | across c _ => pin true c

def Tile.R : Tile → Tip
  | plain k => k.R
  | skew s _ => pin (!s) false
  | across c _ => pin false c

def Tile.len : Tile → Nat
  | plain k => k.len
  | skew _ m => 2*m+2
  | across _ m => 2*m+1

def mass (l : List Tile) := total (fun k => (k.len:Int)+1) l
def Touch (l : List Tile) (c : Bool) :=
  ∃ k ∈ l, ∃ s, k.L=pin s c ∨ k.R=pin s c

/-- An unoriented trail. Every joint consumes two actual opposite-side
    sockets of equal color. Order in the inventory is immaterial. -/
inductive Trail : List Tile → Tip → Tip → Prop where
  | leaf (k) : Trail [k] k.L k.R
  | inv (k) : Trail [k] k.R k.L
  | cat {a b s c l r} : Trail l a (pin s c) → Trail r (pin (!s) c) b → Trail (l++r) a b
  | perm {l r : List Tile} {a b} : l.Perm r → Trail l a b → Trail r a b

variable {l r : List Tile} {a b : Tip} {s c d : Bool}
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

def SplitAt (l : List Tile) (a b : Tip) (c : Bool) :=
  ∃ x y s, l.Perm (x++y) ∧ Trail x a (pin s c) ∧ Trail y (pin (!s) c) b
def Expose (l : List Tile) (a b : Tip) (c : Bool) :=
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

def Circle (l : List Tile) := ∃ s c, Trail l (pin s c) (pin (!s) c)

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


def value (l : List Tile) := if mass l=2 then (-6:Int) else if mass l=4 then -2 else 2
theorem mass_perm (p : l.Perm r) : mass l=mass r := total_perm _ p
theorem mass_cat : mass (l++r)=mass l+mass r := total_append _ _ _

def Ready (l : List Tile) (a b : Tip) (d : D) : Prop :=
  ∃ x y n g, P x y n g ∧ agrees x a ∧ agrees y b ∧ mass l=n+1 ∧
    d=tag x a+tag y b+solid g (3*n)

variable {d e f g : D} {col : Bool}
theorem Ready.flip (p : Ready l a b d) : Ready l b a d := by
  obtain ⟨x,y,n,g,k,u,v,w,e⟩ := p
  exact ⟨_,_,_,_,k.flip,v,u,w,by rw [e]; ac_rfl⟩
theorem Ready.perm (p : Ready l a b d) (h : l.Perm r) : Ready r a b d := by
  unfold Ready at *
  rw [←mass_perm h]
  exact p
theorem Ready.cat (p : Ready l a (pin s col) d) (q : Ready r (pin (!s) col) b e) :
    ∃ f, Sew (d+e) f ∧ Ready (l++r) a b f := by
  obtain ⟨x,u,n,h,k,z,v,w,rfl⟩ := p
  obtain ⟨y,t,m,j,k',z',v',w',rfl⟩ := q
  have c : u.c=y.c := Eq.trans v (Eq.symm z')
  let ctx := tag x a+tag t b+solid h (3*n)+solid j (3*m)
  refine ⟨joint u y+ctx,((Sew.stitch s c).beside (.stay ctx)).move ?_ rfl,_,_,_,_,
    k.cat k' c,z,v',by rw [mass_cat]; omega,?_⟩
  · simp only [ctx,tag]; ac_rfl
  · apply dex <;> intros <;> simp [ctx,joint,solid] <;> first | ac_rfl | omega

/-- A closed component contributes its true tariff, including common
    edges. Its normalization differs by -6, -2, or +2. -/
theorem Ready.close (p : Ready l (pin s col) (pin (!s) col) d) :
    ∃ a i, Sew d a ∧ Raw.Empty a ∧ F a.body i ∧ 2*i=a.w+value l := by
  obtain ⟨x,y,n,g,k,m,t,w,rfl⟩ := p
  have c : x.c=y.c := Eq.trans m (Eq.symm t)
  have v := k.parity
  rw [if_pos c] at v
  refine ⟨_,ring n,(Sew.stitch s c).beside (.stay (solid g (3*n))),?_,F.closed k c,?_⟩
  · simp [Raw.Empty,joint,solid]
  · simp only [dw,joint,solid,value,w,ring]
    repeat' split
    all_goals omega
theorem Ready.endpoints {x y : Bool} (p : Ready l (free x) (free y) d) :
    ∃ i, Raw.Empty d ∧ F d.body i ∧ 2*i=d.w+ov x y := by
  obtain ⟨u,v,n,g,k,z,o,w,rfl⟩ := p
  simp only [agrees] at z o
  subst x; subst y
  refine ⟨_,?_,F.opened k,?_⟩
  · simp [Raw.Empty,tag,solid]
  · have := k.parity
    simp [fee,tag,solid,ov]
    split <;> split at this <;> first | omega | simp_all

inductive Source : List Tile → D → Prop where
  | nil : Source [] 0
  | atom {k : Tile} {a} : Ready [k] k.L k.R a → Source [k] a
  | add {l r d e} : Source l d → Source r e → Source (l++r) (d+e)

theorem Source.take {k : Tile} (p : Source l d) (m : k ∈ l) :
    ∃ a b, d=a+b ∧ Ready [k] k.L k.R a ∧ Source (l.erase k) b := by
  induction p with
  | nil => simp at m
  | @atom z a r =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,_,(d0 _).symm,r,by simp; exact .nil⟩
  | @add l r d e p q ih jh =>
    by_cases h : k∈l
    · obtain ⟨a,b,v,u,w⟩ := ih h
      rw [List.erase_append_left _ h]
      exact ⟨_,_,by rw [v]; ac_rfl,u,w.add q⟩
    · obtain ⟨a,b,v,u,w⟩ := jh (by simpa [h] using m)
      rw [List.erase_append_right _ h]
      exact ⟨_,_,by rw [v]; ac_rfl,u,p.add w⟩

theorem Source.empty (p : Source l d) (e : l=[]) : d=0 := by
  induction p with
  | nil => rfl
  | atom => contradiction
  | add _ _ ih jh =>
    simp at e
    simp [ih e.1,jh e.2]

theorem Source.perm (p : Source l d) (e : l.Perm r) : Source r d := by
  induction r generalizing l d with
  | nil => rw [p.empty (by simpa using e)]; exact .nil
  | cons k r ih =>
    have m := e.mem_iff.mpr (.head _)
    obtain ⟨a,b,rfl,u,w⟩ := p.take m
    have q : (l.erase k).Perm r := List.Perm.cons_inv ((List.perm_cons_erase m).symm.trans e)
    exact (Source.atom u).add (ih w q)

theorem Source.split (p : Source (l++r) d) :
    ∃ a b, d=a+b ∧ Source l a ∧ Source r b := by
  induction l generalizing d with
  | nil => exact ⟨0,_,(zd _).symm,.nil,p⟩
  | cons k l ih =>
    obtain ⟨a,b,v,u,w⟩ := p.take (k:=k) (by simp)
    simp at w
    obtain ⟨x,y,rfl,s,t⟩ := ih w
    exact ⟨_,_,by rw [v]; ac_rfl,(Source.atom u).add s,t⟩

theorem Trail.realize (p : Trail l a b) (q : Source l d) :
    ∃ e, Sew d e ∧ Ready l a b e := by
  induction p generalizing d with
  | leaf k | inv k =>
    obtain ⟨x,y,h,r,t⟩ := q.take (k:=k) (by simp)
    rw [t.empty (by simp),d0] at h
    subst x
    first | exact ⟨_,.stay _,r⟩ | exact ⟨_,.stay _,r.flip⟩
  | perm e _ ih =>
    obtain ⟨x,u,v⟩ := ih (q.perm e.symm)
    exact ⟨_,u,v.perm e⟩
  | cat _ _ ih jh =>
    obtain ⟨x,y,rfl,u,v⟩ := q.split
    obtain ⟨a,z,f⟩ := ih u
    obtain ⟨b,w,g⟩ := jh v
    obtain ⟨c,r,t⟩ := f.cat g
    exact ⟨_,(z.beside w).seq r,t⟩


end Bicolor.Phase
