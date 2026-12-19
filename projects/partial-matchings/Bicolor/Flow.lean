import Std

/-! Integer, half-point normalization. No external libraries. -/
namespace Bicolor

def mag (x : Int) := max x (-x)
def pos (x : Int) := max 0 x

/-- Twice the number of terminal orientation violations. -/
def mismatch (a b t : Int) := mag (a-t) + mag (b-t)

/-- Twice the minimum odd path count. -/
def q2 (a b m : Int) := max (mag (a-b)) (mag a + mag b - 2*m)
def q (a b m : Int) := q2 a b m / 2

/-- Color R has imbalance a, color B has imbalance -b. -/
structure Bounds (a b m nR nB : Int) : Prop where
  bm : 0 ≤ m
  ar : -nR ≤ a
  ra : a ≤ nR
  bb : -nB ≤ b
  rb : b ≤ nB
  pa : a % 2 = m % 2
  pb : b % 2 = m % 2
  pr : nR % 2 = m % 2
  ps : nB % 2 = m % 2

structure Feasible (m nR nB t : Int) : Prop where
  lo : -m ≤ t
  hi : t ≤ m
  rlo : -nR ≤ t
  rhi : t ≤ nR
  blo : -nB ≤ t
  bhi : t ≤ nB
  parity : t % 2 = m % 2

def bestFlow (a b m : Int) : Int :=
  if 0 < min a b then min (min a b) m
  else if max a b < 0 then max (max a b) (-m)
  else m % 2

variable {a b m nR nB t : Int}

theorem flow_lb (a b : Int) (lt : -m ≤ t) (ht : t ≤ m) :
    q2 a b m ≤ mismatch a b t := by
  unfold q2 mismatch mag
  omega

theorem flow_allowed (H : Bounds a b m nR nB) :
    Feasible m nR nB (bestFlow a b m) := by
  rcases H with ⟨_,_,_,_,_,_,_,_,_⟩
  unfold bestFlow
  split
  · by_cases hab : a ≤ b
    · rw [Int.min_eq_left hab]
      by_cases ham : a ≤ m
      · rw [Int.min_eq_left ham]; constructor <;> omega
      · rw [Int.min_eq_right (by omega : m ≤ a)]; constructor <;> omega
    · rw [Int.min_eq_right (by omega : b ≤ a)]
      by_cases hbm : b ≤ m
      · rw [Int.min_eq_left hbm]; constructor <;> omega
      · rw [Int.min_eq_right (by omega : m ≤ b)]; constructor <;> omega
  · split
    · by_cases hab : a ≤ b
      · rw [Int.max_eq_right hab]
        by_cases hbm : -m ≤ b
        · rw [Int.max_eq_left hbm]; constructor <;> omega
        · rw [Int.max_eq_right (by omega : b ≤ -m)]; constructor <;> omega
      · rw [Int.max_eq_left (by omega : b ≤ a)]
        by_cases ham : -m ≤ a
        · rw [Int.max_eq_left ham]; constructor <;> omega
        · rw [Int.max_eq_right (by omega : a ≤ -m)]; constructor <;> omega
    · constructor <;> omega

set_option maxHeartbeats 2000000 in
theorem flow_exact (H : Bounds a b m nR nB) :
    mismatch a b (bestFlow a b m) = q2 a b m := by
  have T := flow_allowed H
  apply Int.le_antisymm _ (flow_lb a b T.lo T.hi)
  rcases H with ⟨_,_,_,_,_,_,_,_,_⟩
  unfold bestFlow
  split
  · by_cases h : a ≤ b
    · rw [Int.min_eq_left h]; unfold q2 mismatch mag; omega
    · rw [Int.min_eq_right (by omega : b ≤ a)]; unfold q2 mismatch mag; omega
  · split
    · by_cases h : a ≤ b
      · rw [Int.max_eq_right h]; unfold q2 mismatch mag; omega
      · rw [Int.max_eq_left (by omega : b ≤ a)]; unfold q2 mismatch mag; omega
    · unfold q2 mismatch mag; omega

theorem q_even (ha : a % 2 = m % 2) (hb : b % 2 = m % 2) :
    2 * q a b m = q2 a b m := by
  unfold q q2 mag
  omega

theorem optimum_flow (H : Bounds a b m nR nB) :
    ∃ t, Feasible m nR nB t ∧ mismatch a b t = 2*q a b m ∧
        ∀ x, Feasible m nR nB x → mismatch a b t ≤ mismatch a b x := by
  refine ⟨_,flow_allowed H,?_,?_⟩
  · rw [flow_exact H, q_even H.pa H.pb]
  · intro x hx
    rw [flow_exact H]
    exact flow_lb a b hx.lo hx.hi

/-- One variable for each bridge direction. -/
theorem bridge_orientation (H : Feasible m nR nB t) :
    ∃ i j : Int, 0 ≤ i ∧ 0 ≤ j ∧ i + j = m ∧ i - j = t := by
  rcases H with ⟨_,_,_,_,_,_,_⟩
  exact ⟨(m+t)/2, (m-t)/2, by omega⟩

/-- Choose preferred red sources first. i of red and j of blue flow in. -/
theorem terminal_orientation (R B t : Int) (hr : 0 ≤ R) (hb : 0 ≤ B)
    (hl : -(R+B) ≤ t) (hu : t ≤ R+B) (hp : t % 2 = (R+B) % 2) :
    ∃ i j : Int, 0 ≤ i ∧ i ≤ R ∧ 0 ≤ j ∧ j ≤ B ∧
      2*(i+j)-(R+B) = t ∧ 2*(R-i+j) = mag (R-B-t) := by
  refine ⟨min R ((R+B+t)/2),max 0 ((R+B+t)/2-R),?_⟩
  unfold mag
  omega

theorem opposite_sides (fi fo gi go' : Int) (side : fi+fo = gi+go')
    (flow : fi+gi = fo+go') : fi = go' ∧ fo = gi := by omega

/-- A constructive correspondence between arbitrary lists of equal length. -/
inductive Pairing {α β : Type} : List α → List β → List (α × β) → Prop where
  | nil : Pairing [] [] []
  | cons {x y xs ys l} : Pairing xs ys l → Pairing (x::xs) (y::ys) ((x,y)::l)

theorem pair_all {α β : Type} (xs : List α) (ys : List β)
    (h : xs.length = ys.length) : ∃ p, Pairing xs ys p := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all; exact ⟨_, .nil⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨p,hp⟩ := ih ys (by simpa using h)
      exact ⟨_,.cons hp⟩

end Bicolor
