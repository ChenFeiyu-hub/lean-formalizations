import Std

/-!
# The three-class example with 22 endpoints

Before prescribing a bond, each cycle alternates between whole fragments
on F and G. Their sizes on F are 1 (isolated) or 2 (a unit path), and
on G are 1 (isolated) or 4 (a path of length three). Each cycle is even
because its edge colours alternate. We use these counts directly.

The price calculation below starts from the four cycle profiles after
prescribing the bond. The correspondence to the labelled graph, the
enumeration of partner tables and the edit-distance formula are separate
inputs to these arithmetic results.
-/

namespace TernaryCheck

/-- Fragment counts for one alternating cycle before prescribing the bond. -/
structure Cycle where
  f1 : Nat
  f2 : Nat
  g1 : Nat
  g4 : Nat
  nonempty : 0 < f1 + f2
  balanced : f1 + f2 = g1 + g4
  even : ∃ t : Nat, f1 + 2*f2 + g1 + 4*g4 = 2*t

namespace Cycle

def size (c : Cycle) : Nat := c.f1 + 2*c.f2 + c.g1 + 4*c.g4
def common (c : Cycle) : Nat := if c.size = 2 then 1 else 0
def four (c : Cycle) : Nat := if c.size = 4 then 1 else 0
def six (c : Cycle) : Nat := if c.size = 6 then 1 else 0

/-- Each size-four G fragment contributes at least two above the
four-vertex baseline. Only a common edge can fall below that baseline. -/
theorem length_bound (c : Cycle) : 4 + 2*c.g4 ≤ c.size + 2*c.common := by
  have ha := c.nonempty
  have hb := c.balanced
  obtain ⟨t, ht⟩ := c.even
  unfold common size
  split <;> omega

/-- The same side counts force a four-cycle to use four isolated vertices. -/
theorem isolated_bound (c : Cycle) :
    c.common + 2*c.four ≤ c.f1 ∧ c.common + 2*c.four ≤ c.g1 := by
  have ha := c.nonempty
  have hb := c.balanced
  unfold common four size
  split <;> split <;> omega

/-- In the example a cycle with no isolated vertices stays in one class.
That class has a single size-two fragment on F. -/
def singleClass (c : Cycle) : Prop := c.f1 = 0 → c.g1 = 0 → c.f2 ≤ 1

theorem saturated_shape (c : Cycle) (h : c.singleClass)
    (hf : c.common = c.f1) (hg : c.common = c.g1) :
    c.common + c.six = 1 ∧ c.six = c.g4 := by
  have ha := c.nonempty
  have hb := c.balanced
  unfold singleClass at h
  by_cases hc : c.size = 2
  · have h6 : c.size ≠ 6 := by omega
    simp only [common, six, if_pos hc, if_neg h6] at *
    unfold size at hc
    exact ⟨trivial, by omega⟩
  · simp only [common, if_neg hc] at *
    have h2 := h hf.symm hg.symm
    have h6 : c.size = 6 := by unfold size; omega
    simp only [six, if_pos h6]
    exact ⟨trivial, by omega⟩

end Cycle

def total (cs : List Cycle) (f : Cycle → Nat) : Nat := (cs.map f).sum

/-- The bounds add over cycles regardless of the number of classes. -/
theorem cycle_bounds (cs : List Cycle) :
    4*cs.length + 2*total cs Cycle.g4 ≤ total cs Cycle.size + 2*total cs Cycle.common ∧
    total cs Cycle.common + 2*total cs Cycle.four ≤ total cs Cycle.f1 ∧
    total cs Cycle.common + 2*total cs Cycle.four ≤ total cs Cycle.g1 := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    have hl := c.length_bound
    have hi := c.isolated_bound
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- Only the vertex total and the three long G fragments are needed
to exclude five cycles when fewer than two common edges are used. -/
theorem exclude_five (cs : List Cycle) (hn : total cs Cycle.size = 22)
    (hp : total cs Cycle.g4 = 3) (hk : total cs Cycle.common ≤ 1) :
    cs.length ≤ 4 := by
  have h := cycle_bounds cs
  omega

theorem saturated_counts (cs : List Cycle) (h : ∀ c ∈ cs, c.singleClass)
    (hf : total cs Cycle.common = total cs Cycle.f1)
    (hg : total cs Cycle.common = total cs Cycle.g1) :
    total cs Cycle.common + total cs Cycle.six = cs.length ∧
    total cs Cycle.six = total cs Cycle.g4 := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    have hh := h c (by simp)
    have ht : ∀ d ∈ cs, d.singleClass := fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hi := c.isolated_bound
    have hb := cycle_bounds cs
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    have hs := c.saturated_shape hh (by omega) (by omega)
    have hr := ih ht (by omega) (by omega)
    omega

/-- Exactly two common edges and three six-cycles give the maximum.
The statement is conditional on a cycle list with the displayed inventory. -/
theorem five_cycles (cs : List Cycle) (h : ∀ c ∈ cs, c.singleClass)
    (hn : total cs Cycle.size = 22) (hp : total cs Cycle.g4 = 3)
    (hf : total cs Cycle.f1 = 2) (hg : total cs Cycle.g1 = 2) :
    cs.length ≤ 5 ∧ (cs.length = 5 ↔ total cs Cycle.common = 2) ∧
    (cs.length = 5 → total cs Cycle.six = 3) := by
  have hb := cycle_bounds cs
  by_cases hk : total cs Cycle.common = 2
  · have hs := saturated_counts cs h (by omega) (by omega)
    omega
  · have he := exclude_five cs hn hp (by omega)
    omega

private theorem outside_common (cs : List Cycle) :
    total cs Cycle.common ≤ cs.length ∧
    (0 < total cs Cycle.g4 → total cs Cycle.common < cs.length) := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    have h : c.common ≤ 1 ∧ (0 < c.g4 → c.common = 0) := by
      unfold Cycle.common Cycle.size
      split <;> omega
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- With fewer than two common edges all three endpoint scores are
strictly worse than those of two common edges and three six-cycles.
They are the DCJ event count, the cost at (2,3,5) and the SCJ distance.
The scores use only the component formulas for perfect matchings. -/
theorem endpoint_scores (cs : List Cycle) (hn : total cs Cycle.size = 22)
    (hp : total cs Cycle.g4 = 3) (hf : total cs Cycle.f1 = 2)
    (hk : total cs Cycle.common ≤ 1) :
    6 < 11 - cs.length ∧
    30 < 33 + cs.length - 4*total cs Cycle.common - 2*total cs Cycle.four ∧
    18 < 22 - 2*total cs Cycle.common := by
  have he := exclude_five cs hn hp hk
  have hi := cycle_bounds cs
  have hb := (outside_common cs).2 (by omega)
  by_cases hz : total cs Cycle.four = 0 <;> omega

/-! For the four possible profiles after prescribing the bond, take
integer-scaled additive prices with λ = p/q in [0,1]. The subscript
counts the separate six-cycles. The main cycle has 22 − 6j vertices. -/

def cost0 (q p : Nat) := min (10*(q+3*p)) (2*q+10*(q+p))
def cost1 (q p : Nat) := min (7*(q+3*p)) (2*q+7*(q+p)) +
  min (2*(q+3*p)) (2*q+2*(q+p))
def cost2 (q p : Nat) := min (4*(q+3*p)) (2*q+4*(q+p)) +
  2*min (2*(q+3*p)) (2*q+2*(q+p))
def cost3 (q p : Nat) := min (q+3*p) (2*q+(q+p)) +
  3*min (2*(q+3*p)) (2*q+2*(q+p))

/-- The transition occurs at 5/11. The intermediate profiles have
strictly larger cost until the final tie at 1. -/
theorem crossing (q p : Nat) (hq : 0 < q) (hp : p ≤ q) :
    (11*p < 5*q → cost3 q p < cost0 q p) ∧
    (11*p = 5*q → cost3 q p = cost0 q p) ∧
    (5*q < 11*p → p < q → cost0 q p < cost3 q p) ∧
    (p < q → min (cost0 q p) (cost3 q p) < cost1 q p ∧
             min (cost0 q p) (cost3 q p) < cost2 q p) ∧
    (p = q → cost0 q p = cost1 q p ∧ cost1 q p = cost2 q p ∧ cost2 q p = cost3 q p) := by
  unfold cost0 cost1 cost2 cost3
  omega

/-- Difference between the minimum over the four profiles and the
unprescribed profile with two common edges and three six-cycles.
The middle branch is written without subtraction over natural numbers. -/
theorem surcharge (q p : Nat) (hq : 0 < q) (hp : p ≤ q) :
    let before := 3*min (2*(q+3*p)) (2*q+2*(q+p))
    let after := min (min (cost0 q p) (cost1 q p)) (min (cost2 q p) (cost3 q p))
    (11*p ≤ 5*q → after = before + q + 3*p) ∧
    (5*q ≤ 11*p → 2*p ≤ q → after + 8*p = before + 6*q) ∧
    (q ≤ 2*p → after = before + 4*p) := by
  have h := crossing q p hq hp
  have he : min (min (cost0 q p) (cost1 q p)) (min (cost2 q p) (cost3 q p)) =
      min (cost0 q p) (cost3 q p) := by omega
  dsimp only
  rw [he]
  clear h he
  unfold cost0 cost3
  omega

end TernaryCheck
