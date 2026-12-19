import Bicolor.Assemble
namespace Bicolor
set_option maxHeartbeats 1500000

/-- No complementary resources remain for another common edge, 1+1,
    2+0 or all-cross square. This is sufficient, not required of all optima. -/
def Exhausted (x : Cut) (s : Short) : Prop :=
  let z := ((x.f.z:Int)-s.k-s.g2-2*s.p)
  let w := ((x.g.z:Int)-s.k-s.f2-2*s.p)
  (z=0 ∨ w=0) ∧ (x.f.r1=s.hr ∨ x.g.r1=s.hr) ∧
  (x.f.b1=s.hb ∨ x.g.b1=s.hb) ∧
  (x.f.w=s.f2 ∨ w=0) ∧ (x.g.w=s.g2 ∨ z=0) ∧ (z<2 ∨ w<2)

theorem exhausted (x : Cut) : Exhausted x (canonical x) := by
  simp only [Exhausted,canonical,Cut.hr,Cut.hb,Cut.jf,Cut.jg,Cut.k]
  omega

/-- The accounting domain also admits a relaxation: a residual circuit
    not declared short is charged the long tariff. The canonical witness
    exhausts all short shapes. -/
structure Completion (x : Cut) where
  s : Short
  fits : Fits x s
  w : Wiring x s

namespace Completion
variable {x : Cut} (y : Completion x)
def cost := x.D0+(3*(x.r+2*y.s.e x)-x.o+y.w.u)/2+y.w.L-y.s.h-y.s.j-y.s.p
def gap := y.cost-x.value
def oddExtra := (y.w.u-q x.a x.b (y.s.M x))/2
def cycleExtra := y.w.L-y.s.C x

theorem integer_bill :
    (3*(x.r+2*y.s.e x)-x.o+y.w.u)%2 = 0 := by
  have b := y.fits.bounds
  have h := A_flow b.bm b.pa b.pb
  have e := x.book
  have k := y.fits.change.1
  have l := (Wiring.lower y.fits y.w).2.1
  omega

theorem exact_gap :
    y.gap = y.s.E x+(x.h-y.s.h)+y.oddExtra+y.cycleExtra := by
  have b := y.fits.bounds
  have h := A_flow b.bm b.pa b.pb
  have e := x.book
  have k := y.fits.change.1
  have l := (Wiring.lower y.fits y.w).2.1
  unfold gap cost Cut.value oddExtra cycleExtra Short.E net Short.C Cut.c
  omega

theorem terms :
    0 ≤ y.s.E x ∧ 0 ≤ x.h-y.s.h ∧ 0 ≤ y.oddExtra ∧ 0 ≤ y.cycleExtra := by
  have k := y.fits.Ebound
  have p := y.fits.p0
  have d := y.fits.delta
  have h := Wiring.lower y.fits y.w
  unfold pos at k
  unfold Cut.h Short.h oddExtra cycleExtra
  omega

theorem sharp :
    5*y.s.p+pos (y.s.e x-2*y.s.p-1)+(x.h-y.s.h)+y.oddExtra+y.cycleExtra ≤ y.gap := by
  have := y.fits.Ebound
  rw [exact_gap]
  omega

theorem lower : x.value ≤ y.cost := by
  have g := y.exact_gap
  have := y.terms
  unfold gap at g
  omega

theorem equality :
    y.cost = x.value ↔ y.s.E x = 0 ∧ y.s.h = x.h ∧
        y.w.u = q x.a x.b (y.s.M x) ∧ y.w.L = y.s.C x := by
  have g := y.exact_gap
  have h := y.terms
  have l := (Wiring.lower y.fits y.w).2.1
  unfold gap at g
  unfold oddExtra cycleExtra at g h
  omega

theorem budget {t : Int} (b : y.gap ≤ t) :
    y.s.p ≤ t/5 ∧ x.h-y.s.h ≤ t ∧ y.s.e x ≤ t+1 := by
  have h := y.sharp
  have l := y.terms
  have p := y.fits.p0
  unfold pos at h
  omega

theorem forced (h : y.cost = x.value) :
    y.s.hr = x.hr ∧ y.s.hb = x.hb ∧ y.s.p = 0 ∧ y.s.e x ≤ 1 := by
  have u := y.budget (t:=0) (by unfold gap; omega)
  have v := y.fits.delta
  have p := y.fits.p0
  unfold Cut.h Short.h at u
  omega

theorem exception (h : y.cost = x.value) (one : y.s.e x = 1) :
    x.m = 2 ∧ y.s.M x = 0 ∧ y.s.j = x.j+2 ∧ x.c = 1 ∧ y.s.C x = 0 ∧
    x.nR = 0 ∧ x.nB = 0 ∧ y.s.I x = 0 ∧ y.s.J x = 0 := by
  have z := (y.equality.mp h).1
  have p := (y.forced h).2.2.1
  have a := y.fits.change
  have b := y.fits.nonneg
  have d := y.fits.delta
  unfold Short.E net at z
  have small : y.s.M x < x.m := by
    apply Classical.byContradiction
    intro hn
    have v := AC_mono (x.bounds x.m0) (by omega : x.m ≤ y.s.M x)
      a.2.2 d.2.2.1 d.2.2.2.1
    omega
  have c := (C_bounds x.m x.nR x.nB x.i x.l).2.2 (by omega)
  have v := (C_bounds (y.s.M x) x.nR x.nB (y.s.I x) (y.s.J x)).1
  have k := A_lip x.a x.b (by omega : (0:Int) ≤ 1) (by omega : x.m-2*1 ≤ y.s.M x)
  have key : x.c = 1 ∧ y.s.C x = 0 := by unfold Cut.c Short.C; omega
  have caps : x.nR = 0 ∧ x.nB = 0 := by
    have u := key.1
    unfold Cut.c circles at u
    repeat' split at u
    all_goals omega
  have empty : y.s.M x = 0 ∧ y.s.I x = 0 ∧ y.s.J x = 0 := by
    have u := key.2
    simp [Short.C,circles,island,caps] at u
    repeat' split at u
    all_goals omega
  omega
end Completion

/-- An actual canonical minimizer is constructed, without assuming
    feasibility of the equality cases of either lower bound. -/
theorem canonical_minimizer (x : Cut) :
    ∃ y : Completion x, y.s = canonical x ∧ Exhausted x y.s ∧ y.cost = x.value := by
  obtain ⟨w,hu,hl⟩ := Wiring.attain (canonical_fits x)
  let y : Completion x := ⟨_,canonical_fits x,w⟩
  refine ⟨y,rfl,exhausted x,y.equality.mpr ⟨?_,rfl,hu,hl⟩⟩
  simp [y,Short.E,net,Short.e,Short.M,Short.I,Short.J,Short.j,canonical,
    Cut.m,Cut.j,Cut.i,Cut.l]

/-- Minimum with a witness and the universal lower bound. -/
def Minimum {α : Type} (domain : α → Prop) (price : α → Int) (d : Int) : Prop :=
  (∀ y, domain y → d ≤ price y) ∧ ∃ y, domain y ∧ price y = d

theorem bicolor (x : Cut) :
    Minimum (fun _ : Completion x => True) Completion.cost
      (x.D0+x.r-x.h+A x.a x.b x.m+x.c) := by
  obtain ⟨y,_,_,hy⟩ := canonical_minimizer x
  exact ⟨fun z _ => z.lower,y,trivial,hy⟩

theorem bicolor_B2 (x : Cut) :
    Minimum (fun _ : Completion x => True) Completion.cost
      (x.B2+x.c+deficit x.a x.b x.m) := by
  rw [←x.two_corrections x.m0]
  exact bicolor x

theorem bicolor_exhausted (x : Cut) :
    Minimum (fun y : Completion x => Exhausted x y.s) Completion.cost x.value := by
  obtain ⟨y,_,e,h⟩ := canonical_minimizer x
  exact ⟨fun z _ => z.lower,y,e,h⟩

theorem Cut.induced_le (x : Cut) : x.D0 ≤ x.value := by
  have d : x.h ≤ x.r := by
    have := x.xor_formula
    unfold Cut.h hr hb
    unfold Face.reds Face.blues Face.m Face.lR Face.lB at this
    omega
  have c : 0 ≤ x.c := (C_bounds _ _ _ _ _).1
  unfold value A
  omega

end Bicolor
