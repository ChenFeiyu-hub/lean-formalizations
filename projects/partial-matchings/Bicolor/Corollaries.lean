import Bicolor.Accounting
namespace Bicolor
open Routing Edits
set_option maxHeartbeats 900000

/-- For λ=i/j between 1/2 and 1, a=j-i, b=2i-j.
    The value below is in j times ordinary units. -/
def blend (a b d h : Int) := a*d+b*h

theorem blend_edits (i j : Int) :
    blend (j-i) (2*i-j) 2 1 = j ∧
    blend (j-i) (2*i-j) 3 2 = j+i ∧
    blend (j-i) (2*i-j) 5 4 = j+3*i := by
  unfold blend
  omega

theorem blend_mono {a b d h e k : Int} (u : 0 ≤ a) (v : 0 ≤ b)
    (p : d ≤ e) (q : h ≤ k) : blend a b d h ≤ blend a b e k :=
  Int.add_le_add (Int.mul_le_mul_of_nonneg_left p u) (Int.mul_le_mul_of_nonneg_left q v)

theorem blend_eq {a b d h e k : Int} (u : 0 < a) (v : 0 < b)
    (p : d ≤ e) (q : h ≤ k) : blend a b d h = blend a b e k ↔ d=e ∧ h=k := by
  constructor
  · intro he
    unfold blend at he
    have l := Int.mul_le_mul_of_nonneg_left p (show 0 ≤ a by omega)
    have r := Int.mul_le_mul_of_nonneg_left q (show 0 ≤ b by omega)
    constructor
    · by_cases z : d=e
      · exact z
      · have := Int.mul_lt_mul_of_pos_left (show d<e by omega) u
        omega
    · by_cases z : h=k
      · exact z
      · have := Int.mul_lt_mul_of_pos_left (show h<k by omega) v
        omega
  · rintro ⟨rfl,rfl⟩; rfl

namespace Completion
variable {x : Cut}
def H (H0 : Int) (y : Completion x) := H0+x.r+2*y.s.e x
theorem Hlower (H0 : Int) (y : Completion x) : H0+x.r ≤ y.H H0 := by
  have p := y.fits.p0
  have d := y.fits.delta.1
  unfold H
  omega

theorem price_segment (x : Cut) (H0 i j : Int) (_j0 : 0<j) (lo : j≤2*i) (hi : i≤j) :
    Minimum (fun _ : Completion x => True)
      (fun y => blend (j-i) (2*i-j) y.cost (y.H H0))
      (blend (j-i) (2*i-j) x.value (H0+x.r)) := by
  obtain ⟨y,c,_,h⟩ := canonical_minimizer x
  refine ⟨fun z _ => blend_mono (by omega) (by omega) z.lower (z.Hlower H0),y,trivial,?_⟩
  simp [H,Short.e,c,canonical,h]

theorem interior (H0 i j : Int) (lo : j<2*i) (hi : i<j) (y : Completion x) :
    blend (j-i) (2*i-j) x.value (H0+x.r) =
    blend (j-i) (2*i-j) y.cost (y.H H0) ↔ y.cost=x.value ∧ y.s.k=x.k := by
  rw [blend_eq (by omega) (by omega) y.lower (y.Hlower H0)]
  unfold H Short.e
  omega

theorem script_interior {y : Completion x} {u v z d h} (l : Ledger y u v)
    (s : Script v z d h) (t : Solved z) (i j : Int) (lo : j<2*i) (hi : i<j) :
    blend (j-i) (2*i-j) x.value (xorSize u+x.r) =
    blend (j-i) (2*i-j) d h ↔ d=x.value ∧ h=xorSize u+x.r := by
  have w := l.script_gap s t
  rw [blend_eq (by omega) (by omega) w.1 w.2.1]
  omega
end Completion

namespace Tree
structure Branch where
  x : Cut
  y : Completion x

def actual (z : Branch) := z.y.cost
def relaxed (z : Branch) := z.x.value
def gap (z : Branch) := z.y.gap
def bound (z : Branch) :=
  5*z.y.s.p+pos (z.y.s.e z.x-2*z.y.s.p-1)+(z.x.h-z.y.s.h)+z.y.oddExtra+z.y.cycleExtra

theorem sums (xs : List Branch) :
    total gap xs = total actual xs-total relaxed xs ∧
    0 ≤ total gap xs ∧ total bound xs ≤ total gap xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h : gap x = actual x-relaxed x := rfl
    have l : relaxed x ≤ actual x := x.y.lower
    have k : bound x ≤ gap x := x.y.sharp
    simp only [total]
    omega

theorem budget {L T : Int} {xs : List Branch}
    (lb : L ≤ total relaxed xs) (ub : total actual xs ≤ T) :
    total bound xs ≤ total gap xs ∧ total gap xs ≤ T-L := by
  have := sums xs
  omega

theorem local_gap {xs : List Branch} {z : Branch} (hz : z ∈ xs) :
    gap z ≤ total gap xs := by
  induction xs with
  | nil => simp at hz
  | cons x xs ih =>
    have a := (sums xs).2.1
    have b : 0 ≤ gap x := by
      have := x.y.lower
      unfold gap Completion.gap
      omega
    rw [total]
    rcases List.mem_cons.mp hz with rfl|k
    · omega
    · specialize ih k
      omega

theorem zero {L : Int} {xs : List Branch}
    (lb : L ≤ total relaxed xs) (ub : total actual xs ≤ L) :
    ∀ z ∈ xs, z.y.s.E z.x = 0 ∧ z.y.s.h = z.x.h ∧
      z.y.w.u = q z.x.a z.x.b (z.y.s.M z.x) ∧ z.y.w.L = z.y.s.C z.x := by
  intro z hz
  apply z.y.equality.mp
  have a := local_gap hz
  have b := (budget lb ub).2
  have := z.y.lower
  change z.y.cost-z.x.value ≤ total gap xs at a
  omega
end Tree
end Bicolor
