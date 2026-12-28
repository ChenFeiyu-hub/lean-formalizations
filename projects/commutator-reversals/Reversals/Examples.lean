import Reversals.FiniteScan
import Mathlib.Tactic.IntervalCases
import Reversals.Values
import Reversals.LabelFormula

/-! # Exact finite comparisons

The kernel checks the displayed tables, including coverage of the entire
candidate sets. The last section states explicitly how these comparisons
transfer to the commutator score if the table entries equal the labelled
sum. The small tables have full kernel proofs in the Table modules.
For the larger tables the runtime checks are independent of this proof. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

namespace Reversals.Examples
open Scan

def T41 : Triple := ⟨6,9,26⟩
def T59 : Triple := ⟨8,11,40⟩
def T211 : Triple := ⟨56,61,94⟩
def T639 : Triple := ⟨200,207,232⟩

theorem diff25 :
    reading rows25 ⟨8,8,9⟩ + 1285691462815039488 =
      reading rows25 ⟨6,6,13⟩ := by decide +kernel

theorem cover41 : known rows41 T41 ∧ complete rows41 41 0 10 := by decide +kernel
theorem cover59 : known rows59 T59 ∧ complete rows59 59 0 17 := by decide +kernel
theorem cover211 : known rows211 T211 ∧ complete rows211 211 0 62 := by decide +kernel
theorem cover639 : known rows639 T639 ∧ complete rows639 639 0 208 := by decide +kernel

theorem first41 :
    (candidates 41 1 10).length = 10 ∧ (candidates 41 1 11).length = 5 ∧
    checksMin (reading rows41) 41 1 10 ⟨10,12,19⟩ ∧
    checksMin (reading rows41) 41 1 11 ⟨12,14,15⟩ ∧
    late (reading rows41) 41 T41 0 = [12] ∧
    late (reading rows41) 41 T41 1 = [10] := by decide +kernel

theorem upper59 :
    checksMax (reading rows59) 59 0 17 ⟨17,17,25⟩ ∧
    checksMax (reading rows59) 59 0 18 ⟨19,19,21⟩ ∧
    upperCheck (reading rows59) 59 0 T59 17 := by decide +kernel

theorem position59 :
    let f := reading rows59
    let left := f ⟨17,17,25⟩
    let right := f ⟨19,19,21⟩
    2097*(left-right) < 100000*(left-f T59) ∧
      100000*(left-f T59) < 2098*(left-right) := by decide +kernel

theorem sizes211 :
    (candidates 211 0 62).length = 65 ∧ (candidates 211 0 63).length = 52 :=
  by decide +kernel

theorem minima211 :
    checksMin (reading rows211) 211 0 62 ⟨62,62,87⟩ ∧
    checksMin (reading rows211) 211 0 63 ⟨64,64,83⟩ := by decide +kernel

theorem maxima211 :
    checksMax (reading rows211) 211 0 62 ⟨63,63,85⟩ ∧
    checksMax (reading rows211) 211 0 63 ⟨63,63,85⟩ := by decide +kernel

theorem distinct211 :
    checksMin (reading rows211) 211 1 62 ⟨62,64,85⟩ ∧
    reading rows211 T211 < reading rows211 ⟨62,64,85⟩ := by decide +kernel

theorem position211 :
    let f := reading rows211
    let left := f ⟨62,62,87⟩
    let right := f ⟨64,64,83⟩
    left < f T211 ∧ f T211 < right ∧
    2067186589*(right-left) < 10000000000*(f T211-left) ∧
    10000000000*(f T211-left) < 2067186590*(right-left) := by decide +kernel

theorem sizes639 : (List.range 8).map (fun s => (candidates 639 s 208).length) =
    [27,19,12,7,3,1,0,0] := by decide +kernel

theorem late639 : (List.range 8).map (late (reading rows639) 639 T639) =
    [[212],[210],[210],[208],[208],[],[],[]] := by decide +kernel

theorem ordinary639 : (List.range 8).map
    (fun s => (late (reading rows639) 639 T639 s).filter (fun q => decide (q+2 ≤ last 639 s))) =
    [[],[210],[],[208],[],[],[],[]] := by decide +kernel

/-- Interface between the data and the group-theoretic score. -/
def Evaluated (E : Rows) (n : ℕ) : Prop :=
  ∀ p ∈ E, Admissible n 0 2 p.1 ∧ (p.2:ℝ) = Beads.labelled n (Beads.lengths p.1)

theorem agrees_score {n : ℕ} {E : Rows} (he : Evaluated E n) : Agrees E (score n) := by
  intro p hp
  have hh := he p hp
  apply Nat.cast_injective (R:=ℝ)
  exact (Beads.triple hh.1).trans hh.2.symm

theorem transfer211 (he : Evaluated rows211 211) :
    Ordinary (score 211) 211 T211 62 := by
  have hh : 62 ∈ late (reading rows211) 211 T211 0 := by decide +kernel
  have hv := (late_transfer (agrees_score he) cover211.1 cover211.2 0 62).mp hh
  exact ⟨by decide,by decide,((late_exact _ _ _ _ _).mp hv).2.2⟩

theorem transfer59 (he : Evaluated rows59 59) :
    Upper (score 59) 59 0 T59 17 :=
  (upper_transfer (agrees_score he) cover59.1 cover59.2 le_rfl).mp
    ((upper_correct _ _ _ _ _).mp upper59.2.2)

theorem transfer41 (he : Evaluated rows41 41) :
    Spaced (score 41) 41 1 T41 10 := by
  have hh : 10 ∈ late (reading rows41) 41 T41 1 := by decide +kernel
  have hv := (late_transfer (agrees_score he) cover41.1 cover41.2 1 10).mp hh
  exact ⟨by decide,by decide,by decide,((late_exact _ _ _ _ _).mp hv).2.2⟩

theorem transfer639 (he : Evaluated rows639 639) (s q : ℕ) :
    Spaced (score 639) 639 s T639 q ↔ (s = 1 ∧ q = 210) ∨ (s = 3 ∧ q = 208) := by
  have hv : q ∈ late (reading rows639) 639 T639 s ↔
      q ∈ late (score 639) 639 T639 s :=
    late_transfer (agrees_score he) cover639.1 cover639.2 s q
  have hsp : Spaced (score 639) 639 s T639 q ↔
      Admissible 639 s 2 T639 ∧ q+2 ≤ last 639 s ∧ q ∈ late (reading rows639) 639 T639 s := by
    rw [hv,late_exact,Spaced]
    constructor
    · rintro ⟨ht,hj,hq,hl⟩
      exact ⟨ht,hq,hj,by omega,hl⟩
    · rintro ⟨ht,hq,hj,_,hl⟩
      exact ⟨ht,hj,hq,hl⟩
  rw [hsp]
  by_cases hs : s < 8
  · have hh := congrArg (fun l : List (List ℕ) => l[s]?) late639
    simp only [List.getElem?_map,List.getElem?_range,hs,if_true,Option.map_some] at hh
    interval_cases s <;> norm_num [Admissible,T639,last] at hh ⊢ <;>
      simp only [hh] <;> simp <;> omega
  · simp only [Admissible,T639]
    omega

end Reversals.Examples
