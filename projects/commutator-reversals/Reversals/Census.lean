import Reversals.Population
import Reversals.Verify

/-! # Coverage of the independent census

The optional export in the executable prints a row for each element
of the population and the value of result. This file proves its
mathematical input-output specification for arbitrary degree. The
runtime comparisons between rows are a separate check.
-/

namespace Reversals.Runtime
open Scan Examples

theorem population_exact {n : ℕ} {t : Triple} :
    t ∈ population n ↔ Admissible n 0 2 t := candidates_exact

theorem once (n : ℕ) : (population n).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply List.Nodup.map
    · intro a b he
      exact congrArg Triple.j he
    exact List.nodup_range'
  · have hi : (List.range' 2 (n/3+1-2)).Nodup := List.nodup_range'
    apply hi.imp
    intro i j hij t h₁ h₂
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨v,_,he⟩ := List.mem_map.mp h₂
    exact hij (congrArg Triple.i he.symm)

theorem output {n : ℕ} {t : Triple} (ht : t ∈ population n) :
    result n t = (Scan.score n t : ℤ) := score n t (population_exact.mp ht)

def table (n : ℕ) : Rows := (population n).map (fun t => (t,(result n t).toNat))

theorem evaluated (n : ℕ) : Evaluated (table n) n := by
  intro p hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  have ha := population_exact.mp ht
  refine ⟨ha,?_⟩
  simp only [output ht,Int.toNat_natCast,Beads.triple ha]

theorem complete_table (n : ℕ) : complete (table n) n 0 2 = true := by
  apply List.all_eq_true.mpr
  intro t ht
  change t ∈ population n at ht
  simp only [known,record,table,List.find?_isSome]
  simp only [List.any_eq_true,List.mem_map,decide_eq_true_eq]
  exact ⟨(t,(result n t).toNat),⟨t,ht,rfl⟩,rfl⟩

theorem read_table {n : ℕ} {t : Triple} (ht : Admissible n 0 2 t) :
    reading (table n) t = Scan.score n t :=
  (read_correct (agrees_score (evaluated n)) (covers (complete_table n) le_rfl ht)).symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem size211 : (population 211).length = 3605 := by decide +kernel

end Reversals.Runtime
