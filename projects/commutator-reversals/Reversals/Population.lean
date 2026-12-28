import Reversals.Runtime

/-! # All sorted triples for the runtime census

This copy of the candidate generator needs no dependencies beyond Lean.
Census.lean proves agreement with the mathematical scan, absence of
duplicates, and correctness of the integer column.
-/

namespace Reversals.Runtime

def population (n : Nat) : List Triple :=
  ((List.range' 2 (n/3+1-2)).flatMap fun i =>
    (List.range' i ((n-i)/2+1-i)).map fun j => (⟨i,j,n-i-j⟩ : Triple)).filter
    (fun t => decide (Scan.Admissible n 0 2 t))

def result (n : Nat) (t : Triple) : Int := compute t.i t.j t.l n

end Reversals.Runtime
