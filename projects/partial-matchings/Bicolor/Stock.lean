import Bicolor.Cost
namespace Bicolor
set_option maxHeartbeats 900000

/-- A face has three lengths of R-B segment (0,2,≥4), unit and longer
    R-R and B-B segments and tails by port and terminal color. -/
structure Face where
  z : Nat
  w : Nat
  g : Nat
  r1 : Nat
  r3 : Nat
  b1 : Nat
  b3 : Nat
  rr : Nat
  rb : Nat
  br : Nat
  bb : Nat
  deriving Repr, DecidableEq

namespace Face
def m (f : Face) : Int := (f.z : Int) + f.w + f.g
def lR (f : Face) : Int := (f.r1 : Int)+f.r3
def lB (f : Face) : Int := (f.b1 : Int)+f.b3
def reds (f : Face) : Int := f.m + 2*f.lR + f.rr + f.rb
def blues (f : Face) : Int := f.m + 2*f.lB + f.br + f.bb
def odd (f : Face) : Int := f.lR + f.lB + f.rb + f.br
end Face

/-- The unmodified component cost is an additive constant. -/
structure Cut where
  f : Face
  g : Face
  D0 : Int
  red : f.reds = g.reds
  blue : f.blues = g.blues

namespace Cut
variable (x : Cut)
def R : Int := (x.f.rr : Int) + x.g.rr
def S : Int := (x.f.rb : Int) + x.g.rb
def T : Int := (x.f.br : Int) + x.g.br
def U : Int := (x.f.bb : Int) + x.g.bb
def nR := x.R+x.S
def nB := x.T+x.U
def a := x.R-x.S
def b := x.U-x.T
def k := min (x.f.z : Int) x.g.z
def r := x.f.reds+x.f.blues-2*x.k
def o := x.f.odd+x.g.odd
def hr := min (x.f.r1 : Int) x.g.r1
def hb := min (x.f.b1 : Int) x.g.b1
def h := x.hr+x.hb
def jf := min (x.f.w : Int) (x.g.z-x.k)
def jg := min (x.g.w : Int) (x.f.z-x.k)
def j := x.jf+x.jg
def m := x.f.m+x.g.m-2*x.k-2*x.j
def i := x.f.lR+x.g.lR-2*x.hr
def l := x.f.lB+x.g.lB-2*x.hb
def c := circles x.m x.nR x.nB x.i x.l
def B2 := x.D0+x.r-x.h+base2 x.a x.b x.m
def value := x.D0+x.r-x.h+A x.a x.b x.m+x.c

/-- k is a maximum common edge count. -/
theorem xor_formula :
    x.r = max (x.f.reds+x.f.blues-2*x.f.z) (x.g.reds+x.g.blues-2*x.g.z) := by
  have := x.red
  have := x.blue
  unfold r k
  omega

theorem ports :
    2*x.f.reds = x.f.m+x.g.m+2*(x.f.lR+x.g.lR)+x.nR ∧
    2*x.f.blues = x.f.m+x.g.m+2*(x.f.lB+x.g.lB)+x.nB := by
  have hr := x.red
  have hb := x.blue
  unfold Face.reds Face.blues at *
  unfold nR nB R S T U
  omega

theorem book : 2*(x.r-x.o-2*x.j) = 2*x.m+x.a+x.b := by
  have ⟨hr,hb⟩ := x.ports
  unfold r o m a b
  unfold nR at hr
  unfold nB at hb
  unfold Face.odd R S T U at *
  omega

theorem tails : 0 ≤ x.R ∧ 0 ≤ x.S ∧ 0 ≤ x.T ∧ 0 ≤ x.U := by
  unfold R S T U
  omega

theorem bounds (hm : 0 ≤ x.m) : Bounds x.a x.b x.m x.nR x.nB := by
  have ⟨hr,hb⟩ := x.ports
  have hs := x.tails
  unfold m nR nB a b at *
  constructor <;> omega

theorem disjoint (hm : 0 ≤ x.m) : x.c = 0 ∨ deficit x.a x.b x.m = 0 :=
  corrections_disjoint (x.bounds hm) _ _

theorem two_corrections (hm : 0 ≤ x.m) :
    x.value = x.B2 + x.c + deficit x.a x.b x.m := by
  have H := x.bounds hm
  unfold value B2
  rw [A_split H.bm H.pa H.pb]
  omega

theorem exact_B2 (hm : 0 ≤ x.m) :
    x.value = x.B2 ↔ x.c = 0 ∧ min x.a x.b ≤ x.m := by
  have h := B2_exact (x.bounds hm) x.i x.l
  unfold B2 value c
  omega
end Cut

/-- Short cycles selected in a completion. f2 means a length-two bridge
    on F matched with a zero bridge on G. -/
structure Short where
  k : Int
  hr : Int
  hb : Int
  f2 : Int
  g2 : Int
  p : Int
  deriving Repr, DecidableEq

def canonical (x : Cut) : Short := ⟨x.k,x.hr,x.hb,x.jf,x.jg,0⟩

structure Fits (x : Cut) (s : Short) : Prop where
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

theorem canonical_fits (x : Cut) : Fits x (canonical x) := by
  constructor <;> simp only [canonical,Cut.hr,Cut.hb,Cut.jf,Cut.jg,Cut.k] <;> omega

namespace Short
variable (s : Short) (x : Cut)
def h := s.hr+s.hb
def j := s.f2+s.g2
def e := x.k-s.k
def M := x.f.m+x.g.m-2*s.k-2*s.j-4*s.p
def I := x.f.lR+x.g.lR-2*s.hr
def J := x.f.lB+x.g.lB-2*s.hb
def C := circles (s.M x) x.nR x.nB (s.I x) (s.J x)
def E := net x.a x.b x.m (s.M x) x.nR x.nB x.i x.l (s.I x) (s.J x) (s.e x) s.p
def Bf := x.f.m-s.k-s.j-2*s.p
def Bg := x.g.m-s.k-s.j-2*s.p
def Rf := x.f.lR-s.hr
def Rg := x.g.lR-s.hr
def Lf := x.f.lB-s.hb
def Lg := x.g.lB-s.hb
end Short

namespace Fits
variable {x : Cut} {s : Short}
theorem stocks (f : Fits x s) :
    0 ≤ s.Bf x ∧ 0 ≤ s.Bg x ∧ 0 ≤ s.Rf x ∧ 0 ≤ s.Rg x ∧ 0 ≤ s.Lf x ∧ 0 ≤ s.Lg x := by
  rcases f with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  unfold Short.Bf Short.Bg Short.Rf Short.Rg Short.Lf Short.Lg Short.j Face.m Face.lR Face.lB
  omega

theorem nonneg (f : Fits x s) : 0 ≤ s.M x ∧ 0 ≤ s.I x ∧ 0 ≤ s.J x := by
  have := f.stocks
  unfold Short.Bf Short.Bg Short.Rf Short.Rg Short.Lf Short.Lg Short.M Short.I Short.J at *
  omega

theorem delta (f : Fits x s) : 2*s.p ≤ s.e x ∧
    s.j-x.j ≤ 2*(s.e x-2*s.p) ∧ x.i ≤ s.I x ∧ x.l ≤ s.J x ∧
    s.hr ≤ x.hr ∧ s.hb ≤ x.hb := by
  rcases f with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  unfold Short.j Short.e Short.I Short.J Cut.j Cut.i Cut.l Cut.hr Cut.hb Cut.jf Cut.jg Cut.k
  omega

theorem change (f : Fits x s) :
    s.M x = x.m+2*(s.e x-(s.j-x.j)-2*s.p) ∧
    x.m-2*(s.e x-2*s.p) ≤ s.M x ∧ s.M x % 2 = x.m % 2 := by
  have := f.delta
  unfold Short.M Cut.m Short.e at *
  omega
end Fits

theorem Cut.m0 (x : Cut) : 0 ≤ x.m := by
  have h := (canonical_fits x).nonneg.1
  simpa [Short.M,canonical,Short.j,Cut.j,Cut.m] using h

theorem Fits.bounds {x : Cut} {s : Short} (f : Fits x s) :
    Bounds x.a x.b (s.M x) x.nR x.nB := by
  have H := x.bounds x.m0
  have := f.change.2.2
  have := f.nonneg.1
  rcases H with ⟨_,_,_,_,_,_,_,_,_⟩
  constructor <;> omega

theorem Fits.Ebound {x : Cut} {s : Short} (f : Fits x s) :
    5*s.p+pos (s.e x-2*s.p-1) ≤ s.E x :=
  net_bound (x.bounds x.m0) f.nonneg.1 f.change.2.2 f.delta.2.2.1 f.delta.2.2.2.1 f.delta.1 f.change.2.1

end Bicolor
