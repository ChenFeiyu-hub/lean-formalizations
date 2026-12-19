import Phase.Resources
/-! The plateau and exceptional alternative hold even when some original
fragments span the cut. Arithmetic adapted from Bicolor.Layers,
Bicolor.Optimal and Bicolor.Minimum. -/
namespace Bicolor.Phase
open Routing Tile
open Raw (fours tally)
set_option maxHeartbeats 2000000


namespace Book

/-- Width of the flat part of the piecewise linear A term. -/
def threshold (x : Book) := max 0 (max (min x.a x.b) (min (-x.a) (-x.b)))
def connected (x : Book) := if x.nR=0 ∧ x.nB=0 then (1:Int) else 0
def slack (x : Book) := pos (x.threshold-x.m)/2 + pos (x.c-x.connected)
def width (x : Book) := min x.j x.slack

/-- The alternative that sacrifices one common edge. -/
def Twin (x : Book) := 1 ≤ x.k ∧ x.m=2 ∧ x.nR=0 ∧ x.nB=0 ∧ x.i=0 ∧ x.l=0 ∧
  x.jf < x.f.w ∧ x.jg < x.g.w

def regular (x : Book) (t : Int) : Short :=
  ⟨x.k,x.hr,x.hb,x.jf-min t x.jf,x.jg-(t-min t x.jf),0⟩
def alternate (x : Book) : Short := ⟨x.k-1,x.hr,x.hb,x.jf+1,x.jg+1,0⟩

variable (x : Book)
theorem height {m : Int} (u : 0 ≤ m) :
    2*A x.a x.b m = max x.a x.b + max m x.threshold -
    ((max x.a x.b + max m x.threshold) % 2) := by
  unfold A threshold
  have : max (max 0 (m+x.a)) (max (m+x.b) (x.a+x.b)) =
      max x.a x.b + max m (max 0 (max (min x.a x.b) (min (-x.a) (-x.b)))) := by omega
  rw [this]; omega

theorem height_even {m : Int} (u : 0 ≤ m) (p : m%2=x.m%2) :
    2*A x.a x.b m = max x.a x.b + max m x.threshold := by
  have h := x.valid
  have v := h.pa
  have w := h.pb
  rw [x.height u]
  unfold threshold
  omega

theorem plateau {t : Int} (ht : 0≤t) :
    A x.a x.b (x.m+2*t) + circles (x.m+2*t) x.nR x.nB x.i x.l =
      A x.a x.b x.m + x.c ↔ t ≤ x.slack := by
  have m0 := x.nonneg
  have a := x.height_even m0 rfl
  have b := x.height_even (m:=x.m+2*t) (by omega) (by omega)
  by_cases z : t=0
  · subst t
    simp only [Int.mul_zero,Int.add_zero]
    unfold slack pos c
    omega
  have h : circles (x.m+2*t) x.nR x.nB x.i x.l=x.connected := by
    simp [circles,connected,show x.m+2*t≠0 by omega]
  rw [h]
  have v : x.connected ≠ x.c → x.m=0 ∧ x.threshold=0 ∧
      -1 ≤ x.c-x.connected ∧ x.c-x.connected ≤ 1 := by
    intro e
    have w := x.valid
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := w
    simp only [connected,c,circles,island,threshold] at *
    repeat' (first | split at e | split)
    all_goals omega
  unfold slack pos
  by_cases k : x.connected=x.c
  · omega
  · specialize v k;omega

theorem width_info : 0 ≤ x.width ∧ x.width ≤ x.j ∧ x.width ≤ x.slack := by
  have f := default_fits x
  have u := f.f0
  have v := f.g0
  simp only [baseShort] at u v
  unfold width j slack pos;omega
theorem one_side : x.jf=0 ∨ x.jg=0 := by
  unfold jf jg k
  omega
theorem regular_fits {t : Int} (n : 0≤t) (u : t≤x.j) : Holds x (x.regular t) := by
  have f := default_fits x
  rcases f with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  simp only [baseShort,Book.j] at *
  constructor <;> simp only [regular] <;> omega
theorem alternate_fits (v : x.Twin) : Holds x x.alternate := by
  have f := default_fits x
  rcases f with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  rcases v with ⟨_,_,_,_,_,_,_,_⟩
  simp only [baseShort] at *
  constructor <;> simp only [alternate] <;> omega
end Book
/-- One interval at the maximum common count, and at most one other vector. -/
def Listed (x : Book) (s : Short) :=
  (∃ t : Int, 0≤t ∧ t≤x.width ∧ s=x.regular t) ∨ (x.Twin ∧ s=x.alternate)

namespace Holds
variable {x : Book} {s : Short}

theorem cap2 (p : Holds x s) : s.f2≤x.jf+x.e s ∧ s.g2≤x.jg+x.e s := by
  have u := p.delta.1
  have z := p.p0
  have m := p.wf
  have n := p.wg
  have j := p.zf
  have k := p.zg
  unfold Book.jf Book.jg Book.e at *
  omega

theorem regular_eq (p : Holds x s) (zero : x.e s=0)
    (hr : s.hr=x.hr) (hb : s.hb=x.hb) (hp : s.p=0) :
    0≤x.j-s.j ∧ x.j-s.j≤x.j ∧ s=x.regular (x.j-s.j) := by
  have i := x.one_side
  have e := p.cap2
  have u := p.f0
  have v := p.g0
  unfold Short.j Book.j Book.e at *
  refine ⟨by omega,by omega,?_⟩
  apply short_ext <;> simp only [Book.regular] <;> omega

theorem regular_E (p : Holds x s) (zero : x.e s=0)
    (hr : s.hr=x.hr) (hb : s.hb=x.hb) (hp : s.p=0) :
    x.E s=0 ↔ x.j-s.j≤x.width := by
  obtain ⟨n,g,_⟩ := p.regular_eq zero hr hb hp
  have m := p.change.1
  have i : x.I s=x.i := by rw [Book.I,hr,Book.i]
  have j : x.J s=x.l := by rw [Book.J,hb,Book.l]
  have z := x.plateau n
  have y : x.M s=x.m+2*(x.j-s.j) := by omega
  unfold Book.E net
  rw [zero,hp,i,j,y]
  unfold Book.width
  unfold Book.c at z
  omega

theorem alt_E (u : x.Twin) : x.E x.alternate=0 := by
  obtain ⟨_,m,r,b,i,l,_,_⟩ := u
  have v := x.valid
  have k : x.a=0 ∧ x.b=0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := v
    omega
  have n : x.M x.alternate=0 := by
    have a := (x.alternate_fits (by unfold Book.Twin;omega)).change.1
    simp only [Book.e,Short.j,Book.alternate,Book.j] at a ⊢
    omega
  have v1 : x.I x.alternate=x.i := rfl
  have v2 : x.J x.alternate=x.l := rfl
  have e : x.e x.alternate=1 := by simp [Book.alternate,Book.e];omega
  rw [Book.E,net,n,e,v1,v2,i,l,m,r,b,k.1,k.2]
  simp [Book.alternate,circles,island,A];decide


theorem forced (v : Holds x s) (k : x.E s=0) (m : s.h=x.h) :
    s.hr=x.hr ∧ s.hb=x.hb ∧ s.p=0 ∧ x.e s≤1 := by
  have u := v.Ebound
  have b := v.delta
  have h := v.p0
  unfold Book.h Short.h at m
  unfold pos at u
  omega

theorem exception (v : Holds x s) (k : x.E s=0) (m : s.h=x.h) (one : x.e s=1) :
    x.m=2 ∧ x.M s=0 ∧ s.j=x.j+2 ∧ x.c=1 ∧ x.C s=0 ∧
    x.nR=0 ∧ x.nB=0 ∧ x.I s=0 ∧ x.J s=0 := by
  have z := k
  have p := (v.forced k m).2.2.1
  have a := v.change
  have b := v.nonneg
  have d := v.delta
  unfold Book.E net at z
  have small : x.M s < x.m := by
    apply Classical.byContradiction
    intro hn
    have v := AC_mono (x.valid) (by omega : x.m ≤ x.M s)
      a.2.2 d.2.2.1 d.2.2.2.1
    omega
  have c := (C_bounds x.m x.nR x.nB x.i x.l).2.2 (by omega)
  have cb := (C_bounds (x.M s) x.nR x.nB (x.I s) (x.J s)).1
  have lip := A_lip x.a x.b (by omega : (0:Int) ≤ 1) (by omega : x.m-2*1 ≤ x.M s)
  have key : x.c = 1 ∧ x.C s = 0 := by unfold Book.c Book.C; omega
  have caps : x.nR = 0 ∧ x.nB = 0 := by
    have u := key.1
    unfold Book.c circles at u
    repeat' split at u
    all_goals omega
  have empty : x.M s = 0 ∧ x.I s = 0 ∧ x.J s = 0 := by
    have u := key.2
    simp [Book.C,circles,island,caps] at u
    repeat' split at u
    all_goals omega
  omega

theorem identify (v : Holds x s) (k : x.E s=0) (m : s.h=x.h) : Listed x s := by
  obtain ⟨hr,hb,p,le⟩ := v.forced k m
  by_cases z : x.e s=0
  · obtain ⟨n,_,q⟩ := v.regular_eq z hr hb p
    exact .inl ⟨_,n,(v.regular_E z hr hb p).mp k,q⟩
  · have d := v.delta
    have w : x.e s=1 := by omega
    obtain ⟨m,_,j,_,_,r,b,i,l⟩ := v.exception k m w
    have k0 := v.k0
    have u := v.wf
    have wg := v.wg
    have t := v.cap2
    unfold Book.e Short.j Book.j at *
    right
    refine ⟨⟨by omega,m,r,b,?_,?_,by omega,by omega⟩,?_⟩
    · rw [Book.I,hr] at i;exact i
    · rw [Book.J,hb] at l;exact l
    apply short_ext <;> simp only [Book.alternate] <;> omega

end Holds
theorem regular_j (x : Book) (t : Int) : (x.regular t).j=x.j-t := by
  simp only [Short.j,Book.j,Book.regular];omega


theorem Listed.resources {x s} (l : Listed x s) : Holds x s ∧ x.E s=0 ∧ s.h=x.h := by
    rcases l with ⟨t,n,b,rfl⟩|⟨v,rfl⟩
    · have f := x.regular_fits n (Int.le_trans b x.width_info.2.1)
      refine ⟨f,?_,rfl⟩
      rw [f.regular_E (by simp [Book.e,Book.regular]) rfl rfl rfl,regular_j];omega
    · exact ⟨x.alternate_fits v,Holds.alt_E v,rfl⟩
theorem twin_width {x : Book} (v : x.Twin) : x.width=0 := by
  have h := x.valid
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  obtain ⟨_,m,r,b,i,l,_,_⟩ := v
  have t : x.threshold=0 := by unfold Book.threshold;omega
  have j := x.width_info
  have k : x.slack=0 := by simp [Book.slack,t,m,pos,Book.connected,Book.c,circles,r,b];decide
  omega

theorem regular_injective {x : Book} {i j : Int} (h : x.regular i=x.regular j) : i=j := by
  have u := congrArg Short.j h
  rw [regular_j,regular_j] at u
  omega

theorem regular_ne_alternate (x : Book) (t : Int) : x.regular t≠x.alternate := by
  intro v
  have := congrArg Short.k v
  simp only [Book.alternate,Book.regular] at this
  omega

end Bicolor.Phase
