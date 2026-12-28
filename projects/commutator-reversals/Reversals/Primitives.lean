/-! # Integer operations shared by the proofs and the runtime table checker -/

namespace Reversals.Fast

def nz (a b : Nat) : Int := if a=b then 1 else Int.subNatNat a b
def parity (k : Nat) : Int := if k%2=0 then 1 else -1

def times (i j k : Nat) (g : Nat → Int) : Int :=
  g i * (if j=i then 1 else g j) * (if k=i ∨ k=j then 1 else g k)

def ok (i j k x z : Nat) : Bool :=
  x<z ∨ x=i+z ∨ x=j+z ∨ x=k+z

def displace (a b c i j k x : Nat) :=
  (if x=i then a else 0) + (if x=j then b else 0) + (if x=k then c else 0)

def test (i j k : Nat) (z : Nat → Nat) :=
  ok i j k i (z i) && ok i j k j (z j) && ok i j k k (z k)

def den (i j k : Nat) (z : Nat → Nat) :=
  times i j k (fun x => times i j k (fun y =>
      if x<y then Int.subNatNat x y * Int.subNatNat (z x+y) (x+z y) else 1))

def exactDiv (x y : Int) := if y=0 then 0 else x/y

def addUp (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => addUp g n + g n

def topPair (a b x y : Nat) := (a+y-x)*(b+x-y)
def botPair (a b x y : Nat) := Int.subNatNat x y * Int.subNatNat (a+y) (x+b)

def bot (a b c i j k : Nat) :=
  botPair a b i j*botPair a c i k*botPair b c j k

def extra (g : Nat → Int) (lo hi : Nat) : List Nat → Int
  | [] => 0
  | x::xs =>
      (if lo ≤ x ∧ x < hi ∧ x ∉ xs then g x else 0) + extra g lo hi xs

end Reversals.Fast
