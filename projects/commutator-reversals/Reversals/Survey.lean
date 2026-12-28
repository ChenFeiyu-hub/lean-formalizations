import Reversals.Population

/-! # Runtime classification of a table and the adjacent tests

Executed by the census option. The general specifications in Groups
and Adjacent are kernel proofs. The test on the 3,605 computed scores
is executed separately. -/

namespace Reversals.Runtime

abbrev Data := List (Triple × Nat)

def input (n : Nat) : Data := (population n).map (fun t => (t,(result n t).toNat))

def lookup (E : Data) (t : Triple) : Nat :=
  ((E.find? fun p => decide (p.1 = t)).map Prod.snd).getD 0

def latest (p : Nat → Bool) (E : Data) : Nat :=
  E.foldl (fun z row => if p row.2 then max z row.1.i else z) 0

def rankAt (t : Triple) (q : Nat) := (if t.i < q then 1 else 0) + (if t.j < q then 1 else 0)

def beats (up : Bool) (x y : Nat) := if up then decide (x < y) else decide (y < x)

def inCell (n : Nat) (E : Data) (up : Bool) (col : Nat) (row : Triple × Nat) : Bool :=
  let q := latest (beats up row.2) E
  decide (2 ≤ q ∧ q < n/3 ∧ latest (fun y => decide (y = row.2)) E ≤ q ∧ rankAt row.1 q = col)

def cell (n : Nat) (E : Data) (up : Bool) (col : Nat) :=
  (E.filter (inCell n E up col)).length

def counts (n : Nat) (E : Data) (up : Bool) :=
  (cell n E up 0,cell n E up 1,cell n E up 2)

def tests (n : Nat) : List (Triple × Nat) :=
  (population n).flatMap fun t =>
    if t.i%2 = 0 ∧ t.j%2 = 1 then
      (List.range (((n-1)/3-(t.j+1))/2)).map fun k => (t,k)
    else []

def signPair (n : Nat) (E : Data) (t : Triple) (k : Nat) : Bool × Bool :=
  let u := t.j+1+2*k
  let a := lookup E t
  let b := lookup E ⟨u,u,n-2*u⟩
  (decide (b < a),decide (a < b))

def changed (n : Nat) (E : Data) :=
  (tests n).filter fun p => decide (signPair n E p.1 p.2 ≠ signPair n E p.1 (p.2+1))

def checkCells (E : Data) :=
  decide (counts 211 E false = (1717,3,1) ∧ counts 211 E true = (1751,59,5))

def checkChanges (E : Data) :=
  decide (changed 211 E = [(⟨56,61,94⟩,0)])

end Reversals.Runtime
