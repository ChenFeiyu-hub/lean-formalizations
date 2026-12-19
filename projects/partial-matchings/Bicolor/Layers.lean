import Bicolor.Witness

/-! All optimal short-component count vectors, for arbitrary finite stocks. -/
namespace Bicolor
set_option maxHeartbeats 2000000
namespace Cut

/-- Width of the flat part of the piecewise linear A term. -/
def threshold (x : Cut) := max 0 (max (min x.a x.b) (min (-x.a) (-x.b)))
def connected (x : Cut) := if x.nR=0 ∧ x.nB=0 then (1:Int) else 0
def slack (x : Cut) := pos (x.threshold-x.m)/2 + pos (x.c-x.connected)
def width (x : Cut) := min x.j x.slack

/-- The alternative that sacrifices one common edge. -/
def Twin (x : Cut) := 1 ≤ x.k ∧ x.m=2 ∧ x.nR=0 ∧ x.nB=0 ∧ x.i=0 ∧ x.l=0 ∧
  x.jf < x.f.w ∧ x.jg < x.g.w

def regular (x : Cut) (t : Int) : Short :=
  ⟨x.k,x.hr,x.hb,x.jf-min t x.jf,x.jg-(t-min t x.jf),0⟩
def alternate (x : Cut) : Short := ⟨x.k-1,x.hr,x.hb,x.jf+1,x.jg+1,0⟩

variable (x : Cut)
theorem height {m : Int} (u : 0 ≤ m) :
    2*A x.a x.b m = max x.a x.b + max m x.threshold -
    ((max x.a x.b + max m x.threshold) % 2) := by
  unfold A threshold
  have : max (max 0 (m+x.a)) (max (m+x.b) (x.a+x.b)) =
      max x.a x.b + max m (max 0 (max (min x.a x.b) (min (-x.a) (-x.b)))) := by omega
  rw [this]; omega

theorem height_even {m : Int} (u : 0 ≤ m) (p : m%2=x.m%2) :
    2*A x.a x.b m = max x.a x.b + max m x.threshold := by
  have h := x.bounds x.m0
  have v := h.pa
  have w := h.pb
  rw [x.height u]
  unfold threshold
  omega

theorem plateau {t : Int} (ht : 0≤t) :
    A x.a x.b (x.m+2*t) + circles (x.m+2*t) x.nR x.nB x.i x.l =
      A x.a x.b x.m + x.c ↔ t ≤ x.slack := by
  have m0 := x.m0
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
    have w := x.bounds x.m0
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := w
    simp only [connected,c,circles,island,threshold] at *
    repeat' (first | split at e | split)
    all_goals omega
  unfold slack pos
  by_cases k : x.connected=x.c
  · omega
  · specialize v k;omega

theorem width_info : 0 ≤ x.width ∧ x.width ≤ x.j ∧ x.width ≤ x.slack := by
  have f := canonical_fits x
  have u := f.f0
  have v := f.g0
  simp only [canonical] at u v
  unfold width j slack pos;omega
theorem one_side : x.jf=0 ∨ x.jg=0 := by
  unfold jf jg k
  omega
theorem regular_fits {t : Int} (n : 0≤t) (u : t≤x.j) : Fits x (x.regular t) := by
  have f := canonical_fits x
  rcases f with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  simp only [canonical,Cut.j] at *
  constructor <;> simp only [regular] <;> omega
theorem alternate_fits (v : x.Twin) : Fits x x.alternate := by
  have f := canonical_fits x
  rcases f with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  rcases v with ⟨_,_,_,_,_,_,_,_⟩
  simp only [canonical] at *
  constructor <;> simp only [alternate] <;> omega
end Cut
end Bicolor
