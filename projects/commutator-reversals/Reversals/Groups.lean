import Reversals.Survey
import Reversals.Census
import Reversals.StopRule

/-! # The six cells of the full threshold scan

At a fixed target the executable uses maxima over tied and strictly
ordered rows. The specification uses strict inequalities against all
admissible competitors at successive thresholds. -/

namespace Reversals.Runtime
open Scan Examples Finset
set_option maxHeartbeats 1400000
variable {n q : ℕ}

theorem fold_bound (p : ℕ → Bool) (E : Data) (q z : ℕ) :
    E.foldl (fun a row => if p row.2 then max a row.1.i else a) z ≤ q ↔
      z ≤ q ∧ ∀ r ∈ E, p r.2 = true → r.1.i ≤ q := by
  induction E generalizing z with
  | nil => simp
  | cons a E ih =>
    rw [List.foldl_cons,ih]
    cases h : p a.2 <;> simp [h,max_le_iff,and_assoc]

theorem latest_eq (p : ℕ → Bool) (n : ℕ) :
    latest p (input n) = limitOf n 0 (fun u => p (Scan.score n u) = true) := by
  classical
  have eq (q : ℕ) : latest p (input n) ≤ q ↔
      limitOf n 0 (fun u => p (Scan.score n u) = true) ≤ q := by
    rw [latest,fold_bound,limitOf,Finset.sup_le_iff]
    simp only [Nat.zero_le,true_and,input,List.mem_map,mem_filter,List.mem_toFinset]
    constructor
    · rintro h t ⟨ht,he⟩
      have hx : t ∈ population n := ht
      apply h (t,(result n t).toNat) ⟨t,hx,rfl⟩
      simpa only [output hx,Int.toNat_natCast] using he
    rintro h _ ⟨t,ht,rfl⟩
    simp only [output ht,Int.toNat_natCast]
    exact fun he => h t ⟨ht,he⟩
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

def direction (up : Bool) (n : ℕ) (t : Triple) (q : ℕ) :=
  if up then Upper (Scan.score n) n 0 t q else Lower (Scan.score n) n 0 t q

theorem direction_eq (up : Bool) (t : Triple) (hq : 2 ≤ q) :
    direction up n t q ↔ q = latest (beats up (Scan.score n t)) (input n) ∧
      latest (fun y => decide (y = Scan.score n t)) (input n) ≤ q := by
  rw [latest_eq,latest_eq]
  cases up <;> simp [direction,beats,lower_rule hq,upper_rule hq]

/-- Column 0, 1 or 2 records how many of the first two cycles
have already been excluded at the exit threshold. -/
def InClass (n : ℕ) (up : Bool) (col : ℕ) (t : Triple) :=
  ∃ q, 2 ≤ q ∧ q < n/3 ∧ direction up n t q ∧ rankAt t q = col

theorem inCell_iff (n : ℕ) (up : Bool) (col : ℕ) (t : Triple) :
    inCell n (input n) up col (t, Scan.score n t) = true ↔ InClass n up col t := by
  simp only [inCell,decide_eq_true_eq,InClass]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨_,h₁,h₂,(direction_eq _ _ h₁).mpr ⟨rfl,h₃⟩,h₄⟩
  rintro ⟨q,hq,hq',hd,hr⟩
  obtain ⟨he,hb⟩ := (direction_eq _ _ hq).mp hd
  rw [← he]
  exact ⟨hq,hq',hb,hr⟩

open Classical in
noncomputable def group (n : ℕ) (up : Bool) (col : ℕ) :=
  (population n).toFinset.filter (InClass n up col)

theorem group_exact (up : Bool) (col : ℕ) (t : Triple) :
    t ∈ group n up col ↔ Admissible n 0 2 t ∧ InClass n up col t := by
  classical
  rw [group,mem_filter,List.mem_toFinset,population_exact]

theorem cell_correct (n : ℕ) (up : Bool) (col : ℕ) :
    cell n (input n) up col = (group n up col).card := by
  classical
  let f := fun t : Triple => (t,(result n t).toNat)
  let test := (inCell n (input n) up col) ∘ f
  have he : ((population n).filter test).toFinset = group n up col := by
    ext t
    rw [List.mem_toFinset,List.mem_filter,group_exact,← population_exact]
    refine and_congr_right fun ht => ?_
    simpa only [test,Function.comp_apply,f,output ht,Int.toNat_natCast] using
      inCell_iff n up col t
  rw [← he,List.toFinset_card_of_nodup ((once n).filter test)]
  change (((population n).map f).filter (inCell n (input n) up col)).length = _
  rw [List.filter_map,List.length_map]

noncomputable def sizes (n : ℕ) (up : Bool) :=
  ((group n up 0).card,(group n up 1).card,(group n up 2).card)

theorem six_cells :
    checkCells (input 211) = true ↔
      sizes 211 false = (1717,3,1) ∧ sizes 211 true = (1751,59,5) := by
  simp only [checkCells,decide_eq_true_eq,sizes,counts,cell_correct]

end Reversals.Runtime
