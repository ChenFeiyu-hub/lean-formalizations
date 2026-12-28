import Reversals.Survey
import Reversals.Census
import Reversals.Budget

/-! # The exhaustive adjacent-pair test

The generator ranges over the population of all legal triples. The two
parity conditions and the length of the offset list select precisely
the targets with a next opponent. -/

namespace Reversals.Runtime
open Scan Experiment Cutoff
set_option maxHeartbeats 1200000
variable {n k : ℕ} {t : Triple}

theorem tests_exact : (t,k) ∈ tests n ↔
    t = target n t.i (t.j-t.i) ∧ Valid n t.i (t.j-t.i) (k+1) := by
  have ht : (t,k) ∈ tests n ↔ Admissible n 0 2 t ∧
      t.i%2 = 0 ∧ t.j%2 = 1 ∧ k < ((n-1)/3-(t.j+1))/2 := by
    rw [tests,List.mem_flatMap]
    constructor
    · rintro ⟨u,hu,h⟩
      split at h
      next he =>
        obtain ⟨j,hj,hjk⟩ := List.mem_map.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hjk
        exact ⟨population_exact.mp hu,he.1,he.2,List.mem_range.mp hj⟩
      next => simp at h
    · rintro ⟨h,hi,hj,hk⟩
      refine ⟨t,population_exact.mpr h,?_⟩
      rw [if_pos ⟨hi,hj⟩]
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩
  rw [ht]
  clear ht
  rcases t with ⟨i,j,l⟩
  simp only [Admissible,Valid,Cutoff.length,target,Triple.mk.injEq]
  constructor
  · rintro ⟨ha,hi,hj,hk⟩
    exact ⟨⟨trivial,by omega,by omega⟩,ha.1,hi,by omega,by omega,by omega,by omega⟩
  rintro ⟨ha,hi,hj,hk⟩
  have : i ≤ j := by omega
  omega

theorem tests_once (n : ℕ) : (tests n).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro t _
    split
    · exact List.Nodup.map (fun _ _ h => congrArg Prod.snd h) List.nodup_range
    exact List.nodup_nil
  apply (once n).imp
  intro a b hab p ha hb
  dsimp only at ha hb
  split at ha <;> try simp at ha
  split at hb <;> try simp at hb
  obtain ⟨_,_,ha⟩ := ha
  obtain ⟨_,_,hb⟩ := hb
  exact hab (congrArg Prod.fst (ha.trans hb.symm))

theorem sign_correct {i d : ℕ} (h : Valid n i d k) :
    signPair n (input n) (target n i d) k = answer n i d k := by
  have ht : Admissible n 0 2 (target n i d) := by
    unfold Valid Cutoff.length at h
    simp only [Admissible,target]
    omega
  have hu := Cutoff.legal h.legal.1 h.legal.2
  change (decide (Examples.reading (table n) (repeated n (Cutoff.length i d k)) <
      Examples.reading (table n) (target n i d)),
    decide (Examples.reading (table n) (target n i d) <
      Examples.reading (table n) (repeated n (Cutoff.length i d k)))) = _
  rw [read_table ht,read_table hu]
  rfl

theorem changed_exact (n u : ℕ) :
    Needs n u ↔ ∃ p ∈ changed n (input n), u = p.1.j+1+2*p.2 := by
  constructor
  · rintro ⟨i,d,k,h,rfl,he⟩
    have hd : (target n i d).j - (target n i d).i = d := by
      simp only [target]; omega
    refine ⟨(target n i d,k),List.mem_filter.mpr ⟨tests_exact.mpr ?_,?_⟩,rfl⟩
    · rw [hd]
      exact ⟨rfl,h⟩
    · simp only [decide_eq_true_eq,sign_correct h,sign_correct (h.earlier (k:=k) (by omega))]
      exact he
  rintro ⟨⟨t,k⟩,hp,rfl⟩
  obtain ⟨ht,he⟩ := List.mem_filter.mp hp
  obtain ⟨ht',hv⟩ := tests_exact.mp ht
  change decide (signPair n (input n) t k ≠ signPair n (input n) t (k+1)) = true at he
  rw [ht',sign_correct hv,sign_correct (hv.earlier (k:=k) (by omega)),decide_eq_true_eq] at he
  refine ⟨t.i,t.j-t.i,k,hv,?_,he⟩
  have ha := congrArg Triple.j ht'
  simp only [target] at ha
  simp only [Cutoff.length]
  omega

theorem cutoff211 (h : checkChanges (input 211) = true) : J 211 = 62 := by
  rw [checkChanges,decide_eq_true_eq] at h
  have e (u : ℕ) : Needs 211 u ↔ u = 62 := by
    rw [changed_exact,h]
    simp
  have hl := ((e 62).mpr rfl).le
  rcases last_change 211 with he|he
  · omega
  exact (e _).mp he

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem testSize : (tests 211).length = 6545 := by decide +kernel

end Reversals.Runtime
