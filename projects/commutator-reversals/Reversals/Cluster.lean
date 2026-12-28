import Reversals.Boundary
import Reversals.Marks

/-! # The arithmetic cluster, with multiplicities

The floor variable z encodes an open dyadic interval. No endpoints are
rounded into a hit. Multiple marks on the same level count separately. -/

set_option autoImplicit false
namespace Reversals.Boundary
open Finset

def Active (b z h : ℕ) := b+2*h ≤ z ∧ z < b+4+2*h
instance (b z h : ℕ) : Decidable (Active b z h) := by unfold Active; infer_instance

def levelCount (h : ℕ) := h/3+1
def cluster (b z : ℕ) : ℕ :=
  ∑ h ∈ range (z+1), if Active b z h then levelCount h else 0

def threshold (b j : ℕ) := b+2*(3*(j-1)/2)
def locations (h : ℕ) := (range (h/3+1)).image (fun a => h-3*a)

variable {b z h j : ℕ} {η : ℝ}

theorem size (h : ℕ) : (locations h).card = levelCount h := by
  unfold locations levelCount
  rw [card_image_of_injOn,card_range]
  intro i hi k hk he
  simp only [mem_coe,mem_range] at hi hk
  change h-3*i = h-3*k at he
  omega

theorem active_iff (hz : Bin η z) :
    (1 < 2^(b+4+2*h)*η ∧ 2^(b+4+2*h)*η < 16) ↔ Active b z h := by
  rw [show (16:ℝ) = 2^(4:ℕ) by norm_num,exponent hz,Active]
  omega

theorem two_levels (h1 : Active b z h) (h2 : Active b z j) : h ≤ j+1 ∧ j ≤ h+1 := by
  unfold Active at *
  omega

theorem adjacent_distinct (h : ℕ) : Disjoint (locations h) (locations (h+1)) := by
  rw [disjoint_left]
  intro k hk hk'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
  obtain ⟨b,hb,he⟩ := mem_image.mp hk'
  rw [mem_range] at ha hb
  omega

theorem active_bound (ha : Active b z h) : h ∈ range (z+1) := by
  unfold Active at ha
  rw [mem_range]
  omega

theorem cluster_eq (b z : ℕ) :
    cluster b z = if z < b then 0 else 1 + (2*((z-b)/2)+1)/3 := by
  unfold cluster
  split
  · rename_i h
    exact sum_eq_zero fun i _ => if_neg (by unfold Active; omega)
  · rename_i h
    let t := (z-b)/2
    have he (j : ℕ) : (if Active b z j then levelCount j else 0) =
        (if j = t then levelCount j else 0) +
        (if j+1 = t then levelCount j else 0) := by
      unfold Active
      dsimp [t]
      split_ifs <;> omega
    simp_rw [he,sum_add_distrib]
    have ht : t ∈ range (z+1) := by unfold t; rw [mem_range]; omega
    rw [sum_ite_eq',if_pos ht]
    by_cases h0 : t = 0
    · have hz : (z-b)/2 = 0 := h0
      simp [h0,levelCount,hz]
    · have hi : t-1 ∈ range (z+1) := by rw [mem_range] at ht ⊢; omega
      have hh (j : ℕ) : j+1 = t ↔ j = t-1 := by omega
      simp_rw [hh]
      rw [sum_ite_eq',if_pos hi]
      unfold levelCount
      have hres : t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 := by omega
      change t/3+1+((t-1)/3+1) = 1+(2*t+1)/3
      rcases hres with hr|hr|hr <;> omega

theorem cluster_tail (hj : 1 ≤ j) : j ≤ cluster b z ↔ threshold b j ≤ z := by
  rw [cluster_eq,threshold]
  split <;> omega

/-- The multiplicity parameter a and the offset k reconstruct the boundary
layer uniquely, using l=k+a and h=k+3a. -/
theorem reindex (k a : ℕ) :
    k ≤ k+a ∧ a ≤ (k+3*a)/3 ∧ k+3*a-3*a = k ∧
    6*(k+a)-4*k = 2*(k+3*a) := by omega

theorem reindex_inverse (ha : j ≤ h/3) :
    ∃! k, h = k + 3*j := by
  exact ⟨h-3*j,by omega,fun k hk => by omega⟩

end Reversals.Boundary
