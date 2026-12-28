/-! # Triples and admissibility for the library and the executable -/
namespace Reversals

structure Triple where
  i : Nat
  j : Nat
  l : Nat
deriving DecidableEq, Repr

namespace Scan
def Admissible (n s q : Nat) (t : Triple) : Prop :=
  2 ≤ t.i ∧ q ≤ t.i ∧ t.i + s ≤ t.j ∧ t.j + s ≤ t.l ∧ t.i + t.j + t.l = n

instance (n s q : Nat) (t : Triple) : Decidable (Admissible n s q t) := by
  unfold Admissible
  infer_instance

end Scan
end Reversals
