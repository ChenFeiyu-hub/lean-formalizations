import Reversals.Evaluate

/-! # A shorter last sum

For a last start k at depth at least c, the last bead would hit the
staircase. Unless it is one of the earlier starts or it ends at one
of those starts, the assignment contributes zero. Coincidences among
the four exceptions are handled by a set union.
-/

namespace Reversals.Fast
open Finset
set_option maxHeartbeats 1600000

def lastSum (a b c n i j : ℕ) :=
  let g := quick a b c i j
  addUp g c + extra g c (n+1) [i,j,i+c,j+c]

def strip (a b c n i : ℕ) := addUp (fun j =>
  if j=i ∨ j<b ∨ j=b+i then lastSum a b c n i j else 0) (n+1)

def summed (a b c n : ℕ) := addUp (strip a b c n) a

variable {a b c n i j k : ℕ}

theorem extra_eq (g : ℕ → ℤ) (lo hi : ℕ) (xs : List ℕ) :
    extra g lo hi xs = ∑ t ∈ xs.toFinset.filter (fun t => lo ≤ t ∧ t<hi), g t := by
  induction xs with
  | nil => simp [extra]
  | cons x xs ih =>
    rw [extra,ih,List.toFinset_cons]
    by_cases h : x∈xs
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr h)]
      simp [h]
    by_cases ht : lo ≤ x ∧ x < hi
    · rw [filter_insert,if_pos ht,sum_insert (by simp [h])]
      simp [h,ht.1,ht.2]
    rw [filter_insert,if_neg ht,if_neg (fun e => ht ⟨e.1,e.2.1⟩),zero_add]

theorem zeros (hc : 0<c) (hk : c ≤ k) (hi : k≠i) (hj : k≠j) (hi' : k≠i+c)
    (hj' : k≠j+c) : quick a b c i j k = 0 := by
  have e : displace a b c i j k k = c := by simp [displace,hi,hj]
  have h : ¬ok i j k k c = true := by simp only [ok,decide_eq_true_eq]; omega
  simp [quick_eq,fast,test,e,h]

theorem sum_range_eq (g : ℕ → ℤ) (N : ℕ) : addUp g N = ∑ t ∈ range N, g t := by
  induction N with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,ih,Finset.sum_range_succ]

theorem last_eq (a b : ℕ) (hc : 0 < c) (hn : c ≤ n) (i j : ℕ) :
    lastSum a b c n i j = addUp (quick a b c i j) (n+1) := by
  rw [lastSum,sum_range_eq,sum_range_eq,extra_eq]
  rw [← sum_union]
  · apply sum_subset
    · intro x hx
      simp only [mem_union,mem_filter,mem_range] at hx ⊢
      omega
    intro k hk hk'
    simp only [mem_union,mem_filter,mem_range,List.mem_toFinset,List.mem_cons,
      List.not_mem_nil,or_false] at hk hk'
    exact zeros hc (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine disjoint_left.mpr ?_
    intro k hk ht
    exact (not_lt.mpr (mem_filter.mp ht).2.1) (mem_range.mp hk)

theorem strip_eq (a b : ℕ) (hc : 0 < c) (hn : c ≤ n) (i : ℕ) :
    strip a b c n i = plane a b c n i := by
  unfold strip plane
  simp_rw [last_eq a b hc hn]

theorem sparse_eq (a b : ℕ) (hc : 0 < c) (hn : c ≤ n) :
    summed a b c n = reduced a b c n := by
  rw [summed,reduced,funext (strip_eq a b hc hn)]

theorem sparse_certificate (ht : Scan.Admissible n 0 2 ⟨a,b,c⟩) {w : ℕ}
    (h : summed a b c n = (w:ℤ)) : Scan.score n ⟨a,b,c⟩ = w := by
  have hh := ht
  simp only [Scan.Admissible] at hh
  rw [sparse_eq a b (by omega) (by omega)] at h
  exact certificate ht h

end Reversals.Fast
