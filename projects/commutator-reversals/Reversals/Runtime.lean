import Reversals.Primitives
import Reversals.Types

/-! # A memoized version of the exact integer sum

This module uses only the Lean toolchain so the command-line program
can be linked without compiling mathlib to machine code. Verify.lean
proves the cache identity, the evaluation formula and the meaning of
the final Boolean test.
-/

namespace Reversals.Runtime
open Fast

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

structure Cache where
  lookup : Nat → Nat

@[noinline] def memo (f : Nat → Nat) (n : Nat) : Cache :=
  let v := Array.ofFn (fun i : Fin n => f i)
  ⟨fun i => if h : i < n then v[i]'(by simpa [v]) else f i⟩

def term (f : Nat → Nat) (x z : Nat) : Int :=
  if x<z then parity x * f x * f (z-x-1)
  else parity z * ((f x/f (x-z):Nat):Int)

def magnitude (f : Nat → Nat) (a i : Nat) := f i * f (a-i-1) * a

def general (f : Nat → Nat) (a b c i j k : Nat) :=
  let z := displace a b c i j k
  if test i j k z then
    exactDiv (times i j k (fun x =>
      term f x (z x) * times i j k (fun y => nz (y+z x) x))) (den i j k z)
  else 0

def entry (f A B C : Nat → Nat) (a b c i j k : Nat) : Int :=
  if i<a ∧ j<b ∧ k<c ∧ i≠j ∧ i≠k ∧ j≠k then
    let t := A i * B j * C k * topPair a b i j * topPair a c i k * topPair b c j k
    exactDiv (parity (i+j+k) * (t:Int)) (bot a b c i j k)
  else general f a b c i j k

@[noinline] def combine (f A B C : Nat → Nat) (a b c n : Nat) : Int :=
  addUp (fun i => addUp (fun j =>
    if j=i ∨ j<b ∨ j=b+i then
      let g := entry f A B C a b c i j
      addUp g c + extra g c (n+1) [i,j,i+c,j+c]
    else 0) (n+1)) a

def compute (a b c n : Nat) : Int :=
  let f := (memo fact (n+1)).lookup
  combine f (memo (magnitude f a) a).lookup (memo (magnitude f b) b).lookup
    (memo (magnitude f c) c).lookup a b c n

def row (n : Nat) (p : Triple × Nat) : Bool :=
  decide (Scan.Admissible n 0 2 p.1) &&
    decide (compute p.1.i p.1.j p.1.l n = (p.2:Int))

def check (n : Nat) (rows : List (Triple × Nat)) : Bool := rows.all (row n)

end Reversals.Runtime
