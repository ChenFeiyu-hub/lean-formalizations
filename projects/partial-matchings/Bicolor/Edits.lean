import Bicolor.Batch

/-! Alternating-component edit calculus. C k has 2(k+1) edges.
    This layer forgets vertex names. Splits, merges and transfers are
    elementary component effects, with arbitrary surrounding context. -/
namespace Bicolor.Edits
open Routing
set_option maxHeartbeats 1500000

inductive Part where
  | P (n : Nat)
  | C (k : Nat)
  deriving Repr, DecidableEq
open Part

def price : Part → Int
  | P n => (3*(n:Int)+1)/2
  | C k => if k=0 then 0 else if k=1 then 5 else 3*((k:Int)+1)+1
def edges : Part → Int
  | P n => n
  | C k => if k=0 then 0 else 2*((k:Int)+1)

abbrev State := List Part
def phi := total price
def xorSize := total edges

/-- Two prices are carried through every derivation. Parameter 1/2
    uses integer half units; parameter 1 uses unscaled units. -/
inductive Local : State → State → Int → Int → Prop where
  | add (i j) : Local [P i,P j] [P (i+j+1)] 2 1
  | close (i) : Local [P (2*i+1)] [C i] 2 1
  | rewire (i j k l) (eq : i+j = k+l) (d h : Int)
      (kind : (d=3 ∧ h=2) ∨ (d=5 ∧ h=4)) :
      Local [P i,P j] [P k,P l] d h
  | detach (i k) (d h : Int) (kind : (d=3 ∧ h=2) ∨ (d=5 ∧ h=4)) :
      Local [P (i+2*(k+1))] [C k,P i] d h
  | merge (i j) : Local [C i,C j] [C (i+j+1)] 5 4
  | same (xs) (d h : Int) (kind : (d=3 ∧ h=2) ∨ (d=5 ∧ h=4)) :
      Local xs xs d h

inductive Script : State → State → Int → Int → Prop where
  | step {x y d h} : Local x y d h → Script x y d h
  | perm {x y : State} : x.Perm y → Script x y 0 0
  | rev {x y d h} : Script x y d h → Script y x d h
  | frame {x y d h} (t : State) : Script x y d h → Script (x++t) (y++t) d h
  | seq {x y z d h e k} : Script x y d h → Script y z e k → Script x z (d+e) (h+k)

def Controls (x y : State) (d h : Int) :=
  phi x-phi y ≤ d ∧ phi y-phi x ≤ d ∧ xorSize x-xorSize y ≤ h ∧ xorSize y-xorSize x ≤ h

variable {x y z : State} {d h e k : Int}
theorem Local.controls (s : Local x y d h) : Controls x y d h := by
  cases s <;> simp [Controls,phi,xorSize,total,price,edges]
  all_goals repeat' split
  all_goals omega

theorem Script.controls (s : Script x y d h) : Controls x y d h := by
  induction s with
  | step t => exact t.controls
  | perm p => simp [Controls,phi,xorSize,total_perm price p,total_perm edges p]
  | rev _ ih => unfold Controls at *; omega
  | frame _ _ ih =>
    simp only [Controls,phi,xorSize,total_append] at *
    omega
  | seq _ _ ih jh => unfold Controls at *; omega

def Solved (x : State) := ∀ z ∈ x, z = P 0 ∨ z = C 0

theorem Solved.zero (s : Solved x) : phi x = 0 ∧ xorSize x = 0 := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons z t ih =>
    specialize ih (fun p h => s _ (.tail _ h))
    unfold phi xorSize at *
    rcases s z (.head _) with rfl|rfl <;> simp [total,price,edges,ih]

theorem Script.lower (s : Script x y d h) (t : Solved y) : phi x ≤ d ∧ xorSize x ≤ h := by
  have := s.controls
  have := t.zero
  unfold Controls at *
  omega

theorem Script.beside (p : Script x y d h) {w} (q : Script z w e k) :
    Script (x++z) (y++w) (d+e) (h+k) := by
  have b := Script.seq (Script.perm (List.perm_append_comm (l₁:=y) (l₂:=z)))
    ((q.frame y).seq (Script.perm List.perm_append_comm))
  simp only [Int.add_zero,Int.zero_add] at b
  exact (p.frame z).seq b

theorem Solved.beside (a : Solved x) (b : Solved y) : Solved (x++y) := by
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · exact a p h
  · exact b p h

theorem path (n : Nat) : ∃ y, Script [P n] y (price (P n)) (edges (P n)) ∧ Solved y := by
  match n with
  | 0 => exact ⟨[P 0],.perm (.refl _),by simp [Solved]⟩
  | 1 => exact ⟨[C 0],.step (.close 0),by simp [Solved]⟩
  | i+2 =>
    obtain ⟨t,p,done⟩ := path i
    have q : Script [C 0] [C 0] 0 0 := .perm (.refl _)
    have u : Script [P (i+2)] [C 0,P i] 3 2 := .step (.detach i 0 3 2 (by simp))
    refine ⟨[C 0]++t,?_,Solved.beside (by simp [Solved]) done⟩
    rw [show price (P (i+2)) = 3+(0+price (P i)) by simp [price]; omega,
        show edges (P (i+2)) = 2+(0+edges (P i)) by simp [edges]; omega]
    exact u.seq (q.beside p)

theorem cycle (n : Nat) : ∃ y, Script [C n] y (price (C n)) (edges (C n)) ∧ Solved y := by
  match n with
  | 0 => exact ⟨[C 0],.perm (.refl _),by simp [Solved]⟩
  | 1 => exact ⟨[C 0,C 0],.rev (.step (.merge 0 0)),by simp [Solved]⟩
  | i+2 =>
    obtain ⟨t,p,a⟩ := path (2*(i+2)+1)
    refine ⟨t,?_,a⟩
    rw [show price (C (i+2)) = 2+price (P (2*(i+2)+1)) by simp [price]; omega,
        show edges (C (i+2)) = 1+edges (P (2*(i+2)+1)) by simp [edges]; omega]
    exact (Script.rev (.step (.close _))).seq p

theorem attain (x : State) : ∃ y, Script x y (phi x) (xorSize x) ∧ Solved y := by
  induction x with
  | nil => exact ⟨[],.perm (.refl _),by simp [Solved]⟩
  | cons z x ih =>
    have ex : ∃ y, Script [z] y (price z) (edges z) ∧ Solved y := by
      cases z with
      | P n => exact path n
      | C n => exact cycle n
    obtain ⟨a,p,u⟩ := ex
    obtain ⟨b,q,v⟩ := ih
    exact ⟨a++b,p.beside q,u.beside v⟩

theorem shortest (x : State) :
    (∀ y d h, Script x y d h → Solved y → phi x ≤ d ∧ xorSize x ≤ h) ∧
    ∃ y, Script x y (phi x) (xorSize x) ∧ Solved y :=
  ⟨fun _ _ _ p => p.lower,attain x⟩
end Bicolor.Edits
