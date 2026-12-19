import Std

/- The graph enumeration and structural assumptions are separate.
   This file proves arithmetic implications for integer-scaled prices. -/
namespace PriceCheck

theorem additive (α β : Int) :
    2*(α+4*β) = 2*(α+β)+2*(α+2*β) ↔ α=β := by omega

theorem primitive (α β : Int) (hp : α+β > 0)
    (ht : 2*(α+4*β) = 2*(α+β)+2*(α+2*β)) :
    α > 0 ∧ α+β=2*α ∧ α+2*β=3*α ∧ α+4*β=5*α := by omega

theorem freeTie (x y z : Int) :
    2*z=2*x+2*y ↔ z=x+y := by omega

theorem halfplanes (x y z : Int) :
    (5*y ≤ 3*z ∧ z+2*x ≤ 3*y ∧ z ≤ x+y) ↔
    (2*y=3*x ∧ 2*z=5*x) := by omega

theorem priceTriangle (x y : Int) :
    (2*x+5*y ≤ 4*(3*y-2*x)) ↔ 7*(y-x) ≥ 3*x := by omega

theorem threeClasses (x y z : Int) :
    (2*y-z+6*max (x+y-z) 0 ≤ 2*(2*x-y)) ↔
    (7*z ≥ 2*x+10*y ∧ z ≥ 4*y-4*x) := by omega

theorem threeClassInterval (x y : Int) :
    (7*(3*y-2*x) ≥ 2*x+10*y ∧ 3*y-2*x ≥ 4*y-4*x) ↔
    (11*(y-x) ≥ 5*x ∧ y ≤ 2*x) := by omega

-- Equality of the four-cycle discount and both surcharges.
theorem compatibility (x y z : Int) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let b := min y (min (2*x) z)
    let a := min x b
    let c := min z (2*a+b)
    let r := 2*b-c
    let h6 := min (2*(c-b)) (2*a) - b
    let h8 := min (3*(c-b)) (2*a) - b
    (h8 ≤ r ∧ r ≤ h6) ↔
      ((3*x ≤ 2*y ∧ y < 2*x ∧ z=3*y-2*x) ∨ (y ≥ 2*x ∧ z ≥ 4*x)) := by
  dsimp
  omega

theorem regret (a b c : Int) (ha : 0 < a) (hab : a ≤ b)
    (hba : b ≤ 2*a) (hc : b ≤ c) :
    let t := 2*a-b
    let r := 2*b-c
    let h6 := min (2*(c-b)) (2*a) - b
    let h8 := min (3*(c-b)) (2*a) - b
    let g := max (h8-r) (r-h6)
    0 ≤ g ∧ -2*g ≤ t-r ∧ t-r ≤ 2*g ∧ 0 ≤ t-h6 ∧ t-h6 ≤ 3*g := by
  dsimp
  omega

theorem pathCoefficient (a b z : Int) (_ha : 0 < a) (hab : a ≤ b)
    (_hba : b ≤ 2*a) (hz : z > 0) :
    let twice := z+2*a-2*b+2*max (b-a-z) 0
    (-z) ≤ twice ∧ twice ≤ z := by
  dsimp
  omega

theorem splitOdd (l i j : Int) (hl : 0 < l) (_hi : 0 ≤ i)
    (_hj : 0 ≤ j) (hs : i+j+1=l) :
    let f := fun n : Int => if n=0 then 0 else n/2+1
    (-1) ≤ f i+f j-f l ∧ f i+f j-f l ≤ 1 := by
  dsimp
  split <;> split <;> split <;> omega

-- Each disjunct below is the cost of a minimal script profile in a positive support test.
def Trade (x y z m : Int) : Prop :=
    m = 2*y + 1*z ∨
    m = 4*y ∨
    m = 2*x + 1*z ∨
    m = 2*x + 2*y ∨
    m = 4*x + 1*y ∨
    m = 6*x

def Exception (x y z m : Int) : Prop :=
    m = 2*z ∨
    m = 2*x + 1*y + 1*z ∨
    m = 2*x + 3*y ∨
    m = 4*x + 1*z ∨
    m = 4*x + 2*y ∨
    m = 6*x + 1*y ∨
    m = 8*x

def Release (x y z m : Int) : Prop :=
    m = 1*x + 4*z ∨
    m = 1*x + 2*y + 3*z ∨
    m = 1*x + 3*y + 2*z ∨
    m = 1*x + 4*y + 1*z ∨
    m = 1*x + 5*y ∨
    m = 3*x + 1*y + 3*z ∨
    m = 3*x + 2*y + 2*z ∨
    m = 3*x + 3*y + 1*z ∨
    m = 3*x + 4*y ∨
    m = 5*x + 3*z ∨
    m = 5*x + 1*y + 2*z ∨
    m = 5*x + 2*y + 1*z ∨
    m = 5*x + 3*y ∨
    m = 7*x + 2*z ∨
    m = 7*x + 1*y + 1*z ∨
    m = 7*x + 2*y ∨
    m = 9*x + 1*z ∨
    m = 9*x + 1*y ∨
    m = 11*x

private theorem boundsE (x y z m : Int) (hx : x>0) (hy : y>0) (hz : z>0)
    (alt : Exception x y z m) (a : m ≤ 2*x+2*y) (b : m ≤ 6*x) :
    z ≤ x+y ∧ z ≤ 3*x := by
  unfold Exception at alt
  omega

private theorem boundsT (x y z m : Int) (hy : y>0)
    (alt : Trade x y z m) (a : m ≤ 3*y) (b : z ≤ x+y) :
    (x ≤ y ∧ z+2*x ≤ 3*y) ∨ (y < x ∧ z ≤ y) := by
  unfold Trade at alt
  omega

private theorem boundsR (x y z m : Int) (hx : x>0) (hy : y>0) (hz : z>0)
    (alt : Release x y z m) (a : m ≤ x+3*z) (b : z ≤ 3*x)
    (c : z ≤ x+y) (d : (x ≤ y ∧ z+2*x ≤ 3*y) ∨ (y < x ∧ z ≤ y)) :
    2*y=3*x ∧ 2*z=5*x := by
  unfold Release at alt
  omega

theorem observations (x y z m₁ m₂ m₃ : Int) (hx : x>0) (hy : y>0) (hz : z>0)
    (one : Trade x y z m₁) (two : Exception x y z m₂) (three : Release x y z m₃)
    (a : m₁ ≤ 3*y) (b : m₂ ≤ 2*x+2*y) (c : m₂ ≤ 6*x) (d : m₃ ≤ x+3*z) :
    2*y=3*x ∧ 2*z=5*x := by
  obtain ⟨cap, extra⟩ := boundsE x y z m₂ hx hy hz two b c
  have tr := boundsT x y z m₁ hy one a cap
  exact boundsR x y z m₃ hx hy hz three d extra cap tr


end PriceCheck
