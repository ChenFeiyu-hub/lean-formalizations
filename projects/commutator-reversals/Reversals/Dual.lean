import Reversals.Bounded

/-! # Two crossing counts and the arithmetic contribution

This is the joint count implication of Theorem 1.2. The hypotheses
are local frequencies of the two interior counts and errors of each
fixed boundary tail, both on half intervals. The local estimates for
the signed cells and the boundary approximation remain paper proofs.
-/

noncomputable section
namespace Reversals.Experiment
open Scan Examples Finset
open scoped Classical

def upperTargets (n : ℕ) := (candidates n 0 2).toFinset.filter fun t =>
  t.i < t.j ∧ ∃ q, 2*t.j < q+t.i ∧ q+2 ≤ n/3 ∧ Upper (score n) n 0 t q

theorem upper_exact {n : ℕ} {t : Triple} :
    t ∈ upperTargets n ↔ Admissible n 0 2 t ∧
      t.i < t.j ∧ ∃ q, 2*t.j < q+t.i ∧ q+2 ≤ n/3 ∧ Upper (score n) n 0 t q := by
  simp only [upperTargets,mem_filter,List.mem_toFinset,candidates_exact]

def upperCount (n : ℕ) := (upperTargets n).card

end Reversals.Experiment

namespace Reversals.Grid
open Finset Filter Topology Experiment Phase Poisson
open scoped Classical

variable {B a y : ℝ} {X P : ℕ → ℕ}

def both (B : ℝ) (t u n : ℕ) := bulk B n = t ∧ upperCount n = u

structure DualBlocks (B a : ℝ) : Prop where
  points : ∀ t u r, Residue r →
    SmallBlocks (discrepancy (indicator (both B t u)) (mass a t * mass a u) r)
  exceptional : ∀ j, 1 ≤ j → SmallBlocks (errors B j)

def tripleFreq (B : ℝ) (m j t u : ℕ) :=
  select m (fun _ => atom m) (fun n => boundary B n = j ∧ both B t u n)

def pairFreq (m k u : ℕ) :=
  select m (fun _ => atom m) (fun n => count n = k ∧ upperCount n = u)

theorem three_counts (h : Track X P y) (hd : DualBlocks B a) (j t u : ℕ) :
    Tendsto (fun N => tripleFreq B (X N) j t u) atTop
      (𝓝 (weight y j * (mass a t * mass a u))) :=
  event h (rare h.grows hd.exceptional) _ (hd.points t u) j

theorem pair_split (B : ℝ) (m k u : ℕ) :
    pairFreq m k u = ∑ j ∈ range (k+1), tripleFreq B m j (k-j) u := by
  unfold pairFreq tripleFreq select
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  have ht : ∀ j, (boundary B n = j ∧ both B (k-j) u n) ↔
      boundary B n = j ∧ (bulk B n = k-boundary B n ∧ upperCount n = u) := by
    intro j
    unfold both
    exact and_congr_right fun he => by rw [he]
  simp only [ht,ite_and,sum_ite_eq,mem_range]
  have he := split_count B n
  split_ifs <;> first | rfl | omega

/-- The actual total lower count has the convolution law, independently
of the upper count, under the two stated block estimates. -/
theorem two_counts (h : Track X P y) (hd : DualBlocks B Intensity.total) (k u : ℕ) :
    Tendsto (fun N => pairFreq (X N) k u) atTop
      (𝓝 (limitMass y Intensity.total k * mass Intensity.total u)) := by
  simp_rw [pair_split B]
  unfold limitMass
  rw [sum_mul]
  apply tendsto_finset_sum
  intro j _
  rw [mul_assoc]
  exact three_counts h hd j (k-j) u

end Reversals.Grid
end
