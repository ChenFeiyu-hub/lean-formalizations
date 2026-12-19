import Bicolor.Flow

namespace Bicolor
set_option maxHeartbeats 1500000

def A (a b m : Int) := (max (max 0 (m+a)) (max (m+b) (a+b))) / 2
def base2 (a b m : Int) := pos (m + max a b) / 2
def deficit (a b m : Int) := pos (min a b - m) / 2

def island (n l : Int) := if n = 0 ∧ 0 < l then (1 : Int) else 0
def circles (m nR nB lR lB : Int) :=
  if m = 0 then island nR lR + island nB lB
  else if nR = 0 ∧ nB = 0 then (1 : Int) else 0

theorem A_flow {a b m : Int} (hm : 0 ≤ m)
    (pa : a % 2 = m % 2) (pb : b % 2 = m % 2) :
    4*A a b m = 2*m + a + b + 2*q a b m := by
  rw [q_even pa pb]
  unfold A q2 mag
  omega

theorem A_split {a b m : Int} (hm : 0 ≤ m)
    (pa : a % 2 = m % 2) (pb : b % 2 = m % 2) :
    A a b m = base2 a b m + deficit a b m := by
  unfold A base2 deficit pos
  omega

theorem C_bounds (m n r i j : Int) :
    0 ≤ circles m n r i j ∧ circles m n r i j ≤ 2 ∧
    (m ≠ 0 → circles m n r i j ≤ 1) := by
  unfold circles island
  repeat' split
  all_goals omega

theorem C_drop {m M n r i j I J : Int} (up : m ≤ M) (n0 : 0 ≤ m)
    (ri : i ≤ I) (bj : j ≤ J) (drop : circles M n r I J < circles m n r i j) :
    m = 0 ∧ 0 < M ∧ (n = 0 ∨ r = 0) ∧
    circles m n r i j ≤ circles M n r I J + 1 := by
  unfold circles island at *
  repeat' (first | split at drop | split)
  all_goals omega

theorem A_mono (a b : Int) {m M : Int} (le : m ≤ M) :
    A a b m ≤ A a b M := by unfold A; omega

theorem A_lip (a b : Int) {m M d : Int} (nd : 0 ≤ d) (lb : m-2*d ≤ M) :
    A a b m - d ≤ A a b M := by unfold A; omega

theorem A_from_zero {a b M : Int} (zero : a = 0 ∨ b = 0) (big : 2 ≤ M) :
    A a b 0 + 1 ≤ A a b M := by unfold A; omega

variable {a b m M n r i j I J e p : Int}

theorem corrections_disjoint (H : Bounds a b m n r) (i j : Int) :
    circles m n r i j = 0 ∨ deficit a b m = 0 := by
  rcases H with ⟨_,_,_,_,_,_,_,_,_⟩
  unfold circles island deficit pos
  repeat' split
  all_goals omega

theorem B2_exact (H : Bounds a b m n r) (i j : Int) :
    A a b m + circles m n r i j = base2 a b m ↔
    circles m n r i j = 0 ∧ min a b ≤ m := by
  rw [A_split H.bm H.pa H.pb]
  have c := (C_bounds m n r i j).1
  have pa := H.pa
  have pb := H.pb
  unfold deficit pos
  omega

/-- Monotonicity includes the jump from zero bridges and an empty graph. -/
theorem AC_mono (H : Bounds a b m n r) (le : m ≤ M) (par : M % 2 = m % 2)
    (ri : i ≤ I) (bj : j ≤ J) :
    A a b m + circles m n r i j ≤ A a b M + circles M n r I J := by
  by_cases h : circles M n r I J < circles m n r i j
  · obtain ⟨z,p,one,hc⟩ := C_drop le H.bm ri bj h
    have ha := H.ar
    have hb := H.ra
    have hd := H.bb
    have hf := H.rb
    have t := A_from_zero (a:=a) (b:=b) (M:=M) (by omega) (by omega)
    subst m
    omega
  · have t := A_mono a b le
    omega

def net (a b m M n r i j I J e p : Int) :=
  2*e+p+A a b M-A a b m+circles M n r I J-circles m n r i j

theorem net_bound (H : Bounds a b m n r) (nm : 0 ≤ M) (par : M % 2 = m % 2)
    (ri : i ≤ I) (bj : j ≤ J) (hp : 2*p ≤ e) (loss : m-2*(e-2*p) ≤ M) :
    5*p+pos (e-2*p-1) ≤ net a b m M n r i j I J e p := by
  unfold net pos
  by_cases h : m ≤ M
  · have := AC_mono H h par ri bj
    omega
  · have key := A_lip a b (by omega : 0 ≤ e-2*p) loss
    have c := (C_bounds m n r i j).2.2 (by omega)
    have c' := (C_bounds M n r I J).1
    omega

end Bicolor
