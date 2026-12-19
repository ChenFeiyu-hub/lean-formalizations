import Std

/- The geometric input is the component analysis in the proof of Theorem 2.2.
   Trace starts at residual distance d, ends at zero, uses n events and
   has b distinguished steps that each increase the distance by one. -/
namespace FrontierCheck

inductive Trace : Nat → Nat → Nat → Prop where
  | done : Trace 0 0 0
  | step {d u n b} : d ≤ u + 1 → Trace u n b → Trace d (n+1) b
  | loss {d n b} : Trace (d+1) n b → Trace d (n+1) (b+1)

theorem eventBound {d n b : Nat} (t : Trace d n b) : d+2*b ≤ n := by
  induction t with
  | done => omega
  | step _ _ _ => omega
  | loss _ _ => omega

/- Marked long cycles are read in decreasing order of their weights.
   s entries have lost their mark. v is the sum over surviving entries. -/
inductive Survive : List Nat → Nat → Nat → Prop where
  | nil : Survive [] 0 0
  | keep {ts s v} (a : Nat) : Survive ts s v → Survive (a::ts) s (a+v)
  | lose {ts s v} (a : Nat) : Survive ts s v → Survive (a::ts) (s+1) v

theorem oneDrop {a : Nat} (ts : List Nat) (r : Nat)
    (h : ∀ x ∈ ts, a ≥ x) :
    (ts.drop r).sum ≤ a + (ts.drop (r+1)).sum := by
  induction ts generalizing r with
  | nil => simp
  | cons x xs ih =>
    cases r with
    | zero =>
      have hx := h x (by simp)
      simp
      omega
    | succ r =>
      have h' : ∀ y ∈ xs, a ≥ y := by
        intro y hy
        exact h y (by simp [hy])
      simpa using ih r h'

theorem longestFirst {ts : List Nat} {s v r : Nat}
    (plan : Survive ts s v) (order : ts.Pairwise (· ≥ ·)) (room : s ≤ r) :
    (ts.drop r).sum ≤ v := by
  induction plan generalizing r with
  | nil => simp
  | @keep ts s v a _ ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp order
    have lower := ih hs room
    cases r with
    | zero => simpa using Nat.add_le_add_left lower a
    | succ r =>
      have gap := oneDrop ts r h
      simp only [List.drop_succ_cons]
      omega
  | @lose ts s v a _ ih =>
    have hs := (List.pairwise_cons.mp order).2
    cases r with
    | zero => omega
    | succ r => simpa using ih hs (Nat.le_of_succ_le_succ room)

theorem changeBudget {d n b s v r H Q : Nat} {ts : List Nat}
    (t : Trace d n b) (plan : Survive ts s v) (order : ts.Pairwise (· ≥ ·))
    (lost : s ≤ b) (cap : n ≤ d+2*r+1) (extra : H+2*v ≤ Q) :
    H+2*(ts.drop r).sum ≤ Q := by
  have bound := eventBound t
  have tail := longestFirst plan order (show s ≤ r by omega)
  omega

theorem openClosed (k : Nat) (hk : k ≥ 3) :
    k+1=(k-1)+2 ∧ 4*(k-1)=2*k+2*(k-2) := by omega

theorem sameMark (k l : Nat) (hk : k ≥ 2) (hl : l ≥ 2) :
    (k-1)+(l-1)=(k+l-1)-1 ∧
    4*(k-1)+4*(l-1)=4*((k+l-1)-1) := by omega

theorem markSplit (k i j : Nat) (hi : i ≥ 1) (hj : j ≥ 1) (hh : k=i+j) :
    (i-1)+(j-1)+1=k-1 ∧ 4*(i-1)+4*(j-1)+4=4*(k-1) := by omega

theorem swapOpen (i j : Nat) (h : 3 ≤ i) (hl : i < j) :
    (i-1)+(j+1)=(i+1)+(j-1) ∧ 4*(i-1)+2*j < 2*i+4*(j-1) := by omega

theorem hiddenRow (r α β : Nat) (positive : 0 < α + β)
    (first : (r+1)*α ≤ r*(2*β)) (next : 2*β ≤ α) : False := by
  have eq := Nat.mul_le_mul_left r next
  rw [Nat.succ_mul] at first
  omega

theorem twelveCross (α β : Nat) :
    4*α+16*β=7*α+12*β ↔ 7*β=3*(α+β) := by omega

theorem onlyCandidate (t s : Nat) (h : 3 ≥ t) (k : t>s) (h' : 2*s>t) :
    t=3 ∧ s=2 := by omega

theorem zeroCutPrice (b m a N E : Int)
    (identity : 2*(N+E) = 3*E+2-2*m-2*a) :
    2*N ≤ E+2-2*m-2*b ↔ b ≤ a := by omega


end FrontierCheck
