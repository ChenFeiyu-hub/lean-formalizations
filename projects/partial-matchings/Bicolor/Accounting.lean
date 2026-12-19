import Bicolor.Cycles
import Bicolor.Edits

namespace Bicolor
open Routing Edits Edits.Part
set_option maxHeartbeats 1000000

namespace Edits
def oddP : Part → Int
  | P n => (n:Int)%2
  | C _ => 0
def square : Part → Int
  | C 1 => 1
  | _ => 0
def big : Part → Int
  | C (_+2) => 1
  | _ => 0

theorem bill (x : State) :
    2*phi x = 3*xorSize x+total oddP x-2*total square x+2*total big x := by
  unfold phi xorSize
  induction x with
  | nil => decide
  | cons p xs ih =>
    simp only [total]
    match p with
    | P n => simp [price,edges,oddP,square,big]; omega
    | C 0 | C 1 | C (n+2) => simp [price,edges,oddP,square,big] <;> omega
end Edits

/-- Before/after geometry. These are counts, with common edges
    excluded from xorSize. No shortest-price hypothesis occurs here. -/
structure Ledger {x : Cut} (y : Completion x) (before after : State) : Prop where
  origin : x.D0 = phi before
  length : xorSize after = xorSize before+x.r+2*y.s.e x
  odd : total oddP after = total oddP before-x.o+y.w.u
  fours : total square after = total square before+y.s.h+y.s.j+y.s.p
  longs : total big after = total big before+y.w.L

namespace Ledger
variable {x : Cut} {y : Completion x} {before after : State}
theorem account (l : Ledger y before after) : phi after = y.cost := by
  have := bill before
  have := bill after
  rcases l with ⟨_,_,_,_,_⟩
  unfold Completion.cost
  omega

theorem shortest (l : Ledger y before after) :
    (∀ z d h, Script after z d h → Solved z → y.cost ≤ d ∧ xorSize before+x.r+2*y.s.e x ≤ h) ∧
    ∃ z, Script after z y.cost (xorSize before+x.r+2*y.s.e x) ∧ Solved z := by
  rw [←l.account,←l.length]
  exact Edits.shortest after

theorem script_gap (l : Ledger y before after) {z d h} (s : Script after z d h) (u : Solved z) :
    x.value ≤ d ∧ xorSize before+x.r ≤ h ∧
    d-x.value = (d-phi after) + y.s.E x + (x.h-y.s.h) + y.oddExtra + y.cycleExtra := by
  have k := s.lower u
  have p := y.fits.p0
  have a := y.fits.delta.1
  have b := y.lower
  have e := l.account
  have w := l.length
  have g := y.exact_gap
  unfold Completion.gap at g
  omega
end Ledger

/-- Policies may discard overcharged representations (a residual
    short circuit has to be recorded in the short part). -/
theorem minimum_with_policy (x : Cut) (ok : Completion x → Prop)
    (keeps : ∀ y, Exhausted x y.s → ok y) :
    Minimum ok Completion.cost x.value := by
  obtain ⟨y,_,e,h⟩ := canonical_minimizer x
  exact ⟨fun z _ => z.lower,y,keeps y e,h⟩

/-- Any residual circuit trace obeying its resource and closure conditions
    must be long whenever the short shapes are exhausted. -/
theorem traced_minimum (x : Cut) (traces : Completion x → List (List Circuit.Pair))
    (legal : ∀ y, ∀ t ∈ traces y, Circuit.Available x y.s t ∧ Circuit.closed t) :
    Minimum (fun y => ∀ t ∈ traces y, 4 < Circuit.length t) Completion.cost x.value := by
  apply minimum_with_policy
  intro y he t ht
  exact Circuit.long he (legal y t ht).1 (legal y t ht).2
end Bicolor
