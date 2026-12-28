import Reversals.Base.Layers

/-! # Paired ratios of the two-row degrees -/

namespace Reversals.Trace
open ShapesData

set_option maxHeartbeats 1200000

private theorem pair {n i k : ℤ} (hi : 0 ≤ i) (hik : i+1 ≤ k) (hn : 2*(k+1) ≤ n)
    (inner : d n (i+1) ≤ d n k) (p : n+2 ≤ (n-2*i)*(n-2*k)) :
    d n i ≤ d n (k+1) ∧ (n+2 < (n-2*i)*(n-2*k) → d n i < d n (k+1)) := by
  have h := endpoints n i k
  have pf : 0 < 2 * (n+1-2*i + (n-1-2*k)) * (n+1) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have w := mul_nonneg pf.le (sub_nonneg.mpr p)
  have hl : down n i * down n k ≤ up n i * up n k := by omega
  have di := d_pos (n:=n) hi (by omega)
  have vi := down_pos (n:=n) hi (by omega)
  have uk := up_pos (k:=k) (n:=n) (by omega) hn
  have vk := down_pos (k:=k) (n:=n) (by omega) (by omega)
  have bound : up n i * up n k * d n i ≤ down n i * down n k * d n (k+1) := by
    calc
      _ = up n k * (down n i * d n (i+1)) := by rw [stepD hi (by omega)]; ring
      _ ≤ up n k * (down n i * d n k) := by gcongr
      _ = _ := by rw [mul_left_comm, ← stepD (by omega) (by omega),mul_assoc]
  refine ⟨le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hl di.le).trans bound)
    (mul_pos vi vk), ?_⟩
  intro p'
  have w' := mul_pos pf (sub_pos.mpr p')
  have hl' : down n i * down n k < up n i * up n k := by omega
  exact lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right hl' di).trans_le bound)
    (mul_pos vi vk).le

/-- The weak and strict versions are proved together. The weak boundary occurs in
the statement of the proposition even though the uniqueness claim is strict. -/
theorem paired {n i j : ℤ} (hi : 0 ≤ i) (hij : i < j) (hn : 2*j ≤ n)
    (p : n+2 ≤ (n-2*i)*(n+2-2*j)) :
    d n i ≤ d n j ∧ (n+2 < (n-2*i)*(n+2-2*j) → d n i < d n j) := by
  by_cases h : j = i+1
  · subst j
    rw [show n+2-2*(i+1)=n-2*i by omega] at p ⊢
    have hg := diff n i
    have dp := d_pos (n:=n) hi (by omega)
    have dn := down_pos (n:=n) hi (by omega)
    constructor
    · apply le_of_mul_le_mul_left _ dn
      rw [stepD hi (by omega)]
      exact mul_le_mul_of_nonneg_right (by omega) dp.le
    · intro hs
      apply lt_of_mul_lt_mul_left _ dn.le
      rw [stepD hi (by omega)]
      exact mul_lt_mul_of_pos_right (by omega) dp
  have inner : d n (i+1) ≤ d n (j-1) := by
    by_cases h2 : i+1 = j-1
    · rw [h2]
    have e : (n-2*(i+1))*(n+2-2*(j-1)) =
          (n-2*i)*(n+2-2*j) + 4*(j-i-2) := by ring
    exact (paired (n:=n) (i:=i+1) (j:=j-1) (by omega) (by omega) (by omega) (by omega)).1
  rw [show n+2-2*j=n-2*(j-1) by omega] at p ⊢
  simpa only [sub_add_cancel] using pair hi (k:=j-1) (by omega) (by omega) inner p
termination_by (j-i).toNat
decreasing_by omega

theorem degree_order {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hn : 2*j < n)
    (h : 3*i < n) :
    D n i ≤ D n j ∧ (3*i+1 < n → D n i < D n j) := by
  have e : 3*((n:ℤ)-2*i) ≤ ((n:ℤ)-2*i)*(n+2-2*j) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hh := paired (n:=(n:ℤ)) (i:=i) (j:=j) (by omega) (by omega) (by omega) (by omega)
  rw [scale_D (by omega) (by omega),scale_D (by omega) (by omega)] at hh
  have p : 0 < ((n:ℤ)+1)*(n+2) := mul_pos (by omega) (by omega)
  exact ⟨le_of_mul_le_mul_left hh.1 p,
    fun _ => lt_of_mul_lt_mul_left (hh.2 (by omega)) p.le⟩

end Reversals.Trace
