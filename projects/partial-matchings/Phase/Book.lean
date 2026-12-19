import Phase.Merge

/-! A quota table for arbitrary sides. The conclusions about the plateau
specialize the arithmetic of Bicolor.Stock, Layers and Optimal. No equality
of same-side stocks is required. -/
namespace Bicolor.Phase
open Routing Tile
open Raw (fours tally)
set_option maxHeartbeats 2000000

structure Supply where
  z : Nat
  w : Nat
  r1 : Nat
  b1 : Nat

structure Book where
  f : Supply
  g : Supply
  m0 : Int
  ir : Int
  ib : Int
  nR : Int
  nB : Int
  a : Int
  b : Int
  limits : Bounds a b m0 nR nB
  bars : (f.z:Int)+g.z+f.w+g.w ≤ m0
  red : (f.r1:Int)+g.r1 ≤ ir
  blue : (f.b1:Int)+g.b1 ≤ ib

def supply (l : List Tile) (s : Bool) : Supply :=
  ⟨l.count (plain (.bar s 0)),l.count (plain (.bar s 1)),
    l.count (plain (.loop s true 0)),l.count (plain (.loop s false 0))⟩

theorem budget (l : List Tile) :
    let f := supply l true
    let g := supply l false
    (f.z:Int)+g.z+f.w+g.w≤bridges l ∧ (f.r1:Int)+g.r1≤loops l true ∧
      (f.b1:Int)+g.b1≤loops l false := by
  induction l with
  | nil => decide
  | cons k l ih =>
    simp only [supply,bridges,loops,List.count_cons,total] at ih ⊢
    cases k with
    | plain p =>
      cases p with
      | bar s n =>
        cases s <;> by_cases h : n=0 <;> by_cases q : n=1 <;>
          simp [isBridge,fragment,L,R,Raw.K.L,Raw.K.R,endpoint,Many.bridge,colorLoop,h,q] at ih ⊢ <;> omega
      | loop s c n =>
        cases s <;> cases c <;> by_cases h : n=0 <;>
          simp [isBridge,fragment,L,R,Raw.K.L,Raw.K.R,endpoint,Many.bridge,colorLoop,h] at ih ⊢ <;> omega
      | tail =>
        simp [isBridge,fragment,L,R,Raw.K.L,Raw.K.R,endpoint,Many.bridge,colorLoop] at ih ⊢ <;> omega
    | skew s | across s =>
      cases s <;> simp [isBridge,fragment,L,R,endpoint,Many.bridge,colorLoop] at ih ⊢ <;> omega

def inspect (l : List Tile) (h : evenSides l) : Book :=
  ⟨supply l true,supply l false,bridges l,loops l true,loops l false,tips l true,tips l false,
    delta l true,-delta l false,initBounds h,(budget l).1,(budget l).2.1,(budget l).2.2⟩

namespace Book
variable (x : Book)
def k := min (x.f.z : Int) x.g.z
def hr := min (x.f.r1 : Int) x.g.r1
def hb := min (x.f.b1 : Int) x.g.b1
def h := x.hr+x.hb
def jf := min (x.f.w : Int) (x.g.z-x.k)
def jg := min (x.g.w : Int) (x.f.z-x.k)
def j := x.jf+x.jg
def m := x.m0-2*x.k-2*x.j
def i := x.ir-2*x.hr
def l := x.ib-2*x.hb
def c := circles x.m x.nR x.nB x.i x.l
def M (s : Short) := x.m0-2*s.k-2*s.j-4*s.p
def I (s : Short) := x.ir-2*s.hr
def J (s : Short) := x.ib-2*s.hb
def e (s : Short) := x.k-s.k
def C (s : Short) := circles (x.M s) x.nR x.nB (x.I s) (x.J s)
def Q (s : Short) := q x.a x.b (x.M s)
def E (s : Short) :=
  net x.a x.b x.m (x.M s) x.nR x.nB x.i x.l (x.I s) (x.J s) (x.e s) s.p

theorem bounds {M : Int} (hm : 0≤M) (hp : M%2=x.m0%2) :
    Bounds x.a x.b M x.nR x.nB := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := x.limits
  constructor <;> omega
end Book

def baseShort (x : Book) : Short := ⟨x.k,x.hr,x.hb,x.jf,x.jg,0⟩
structure Holds (x : Book) (s : Short) : Prop where
  k0 : 0 ≤ s.k
  p0 : 0 ≤ s.p
  r0 : 0 ≤ s.hr
  b0 : 0 ≤ s.hb
  f0 : 0 ≤ s.f2
  g0 : 0 ≤ s.g2
  rf : s.hr ≤ x.f.r1
  rg : s.hr ≤ x.g.r1
  bf : s.hb ≤ x.f.b1
  bg : s.hb ≤ x.g.b1
  wf : s.f2 ≤ x.f.w
  wg : s.g2 ≤ x.g.w
  zf : s.k+2*s.p+s.g2 ≤ x.f.z
  zg : s.k+2*s.p+s.f2 ≤ x.g.z

theorem default_fits (x : Book) : Holds x (baseShort x) := by
  constructor <;> simp only [baseShort,Book.hr,Book.hb,Book.jf,Book.jg,Book.k] <;> omega


namespace Holds
variable {x : Book} {s : Short}
theorem nonneg (h : Holds x s) : 0≤x.M s ∧ 0≤x.I s ∧ 0≤x.J s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  have := x.bars
  have := x.red
  have := x.blue
  unfold Book.M Book.I Book.J Short.j
  omega
theorem delta (h : Holds x s) : 2*s.p≤x.e s ∧
    s.j-x.j≤2*(x.e s-2*s.p) ∧ x.i≤x.I s ∧ x.l≤x.J s ∧
    s.hr≤x.hr ∧ s.hb≤x.hb := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  unfold Short.j Book.e Book.I Book.J Book.j Book.i Book.l Book.hr Book.hb Book.jf Book.jg Book.k
  omega
theorem change (h : Holds x s) :
    x.M s=x.m+2*(x.e s-(s.j-x.j)-2*s.p) ∧ x.m-2*(x.e s-2*s.p)≤x.M s ∧
    x.M s%2=x.m%2 := by
  have := h.delta
  unfold Book.M Book.m Book.e at *
  omega
theorem bounds (h : Holds x s) : Bounds x.a x.b (x.M s) x.nR x.nB :=
  x.bounds h.nonneg.1 (by unfold Book.M;omega)
end Holds

theorem Book.nonneg (x : Book) : 0≤x.m := by
  have h := (default_fits x).nonneg.1
  simpa [Book.M,baseShort,Short.j,Book.j,Book.m] using h

theorem Book.valid (x : Book) : Bounds x.a x.b x.m x.nR x.nB :=
  x.bounds x.nonneg (by unfold Book.m;omega)

theorem Holds.Ebound {x s} (h : Holds x s) :
    5*s.p+pos (x.e s-2*s.p-1)≤x.E s :=
  net_bound x.valid h.nonneg.1 h.change.2.2 h.delta.2.2.1 h.delta.2.2.2.1 h.delta.1 h.change.2.1

end Bicolor.Phase
