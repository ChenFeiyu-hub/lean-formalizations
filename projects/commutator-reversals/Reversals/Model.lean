import Reversals.Base.Cycles
import Reversals.Base.Degrees
import Reversals.Scan

/-! # From an individual permutation to a score on sorted triples

The arguments apply at each finite degree. Conjecture A is recorded as
a proposition. It is not an assumption of any result. -/

set_option autoImplicit false
noncomputable section
namespace Reversals

open Named Alt Young Equiv Equiv.Perm Finset
variable {n : ℕ}

/-- The Frobenius identity using the constructed table, with no free table input. -/
theorem frobenius (z : G n) :
    (F z : ℝ) = ∑ x : CycleType n,
      ((n.factorial : ℝ) / (natural n).dim x) * irrep x z := by
  rw [(natural n).toTable.frobenius]
  simp only [Table.H,groupOrder_eq,(natural n).deg,natural_char]

theorem hook_expansion (z : G n) :
    (F z : ℝ) = ∑ x : CycleType n, (hookProduct x : ℝ) * irrep x z := by
  rw [frobenius]
  refine sum_congr rfl ?_
  intro x _
  have hp : ((natural n).dim x : ℝ) ≠ 0 := by
    rw [← (natural n).deg]
    exact (natural n).nonzero x
  congr 1
  apply (div_eq_iff hp).mpr
  exact_mod_cast ((dim_hook x).symm.trans (Nat.mul_comm _ _))

theorem count_congr {z w : G n} (h : shape z = shape w) : F z = F w := by
  apply Nat.cast_injective (R:=ℝ)
  rw [(natural n).toTable.frobenius, (natural n).toTable.frobenius]
  exact sum_congr rfl fun x _ => by rw [(natural n).toTable.χ_shape x h]

theorem count_positive (g : G n) : 0 < F g ↔ sign g = 1 := by
  constructor
  · intro hp
    rcases Int.units_eq_one_or (sign g) with h|h
    · exact h
    · rw [F_vanish h] at hp
      omega
  · intro hs
    obtain ⟨a,b,hab⟩ := (comm_iff g).mpr hs
    unfold F
    apply sum_pos'
    · intros; exact Nat.zero_le _
    · exact ⟨(a,b),mem_univ _,by simp [hab]⟩

theorem observation_even {z : G n} (h : fee z % 2 = 0) :
    N3 (shape z) = F z := by
  rw [N3_comm,correction_vanish ((sign_pos_iff _).mpr h),mul_zero,add_zero]

open scoped Classical in
theorem observation_odd {z : G n} (h : fee z % 2 = 1) :
    N3 (shape z) = 3 * ∑ t : G n, if t.IsSwap then F (z*t) else 0 := by
  rw [N3_comm,F_vanish ((sign_neg_iff _).mpr h),zero_add,odd_correction]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (G n)) _ _ ?_
  intro t
  change (if fee t = 3 then F (z*t⁻¹) else 0) =
    (if (t⁻¹).IsSwap then F (z*t⁻¹) else 0)
  simp only [← fee_eq_three,fee_inv]

def observation (g : G n) : ℕ × ℕ := (fee g,N3 (shape g))

def conjectureA : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ g h : G d, observation g = observation h → IsConj g h

theorem observation_congr {g h : G n} (he : IsConj g h) : observation g = observation h := by
  simp only [observation,fee,(shape_eq_iff _ _).mpr he]

theorem support_bound (x : CycleType n) : 2*ell x ≤ s x := by
  have hc : (nontriv x).card • 2 ≤ (nontriv x).sum :=
    Multiset.card_nsmul_le_sum (fun _ hx => (Multiset.mem_filter.mp hx).2)
  rw [nontriv_card,nontriv_sum,smul_eq_mul,mul_comm] at hc
  exact hc

/-- The initial restriction on an arbitrary rival in Appendix A. -/
theorem rival (x : CycleType n) (h : kappa x = n+3) :
    ell x = m x 1 + 3 ∧ 2*(m x 1 + 3) ≤ n - m x 1 ∧ m x 1 ≤ (n-6)/3 := by
  have hf := fixed_add_support x
  have hs := support_bound x
  unfold kappa at h
  omega

namespace Scan
variable {s' q : ℕ} {t w : Triple}

theorem admissible₂ (ht : Admissible n s' q t) : Admissible n 0 2 t := by
  unfold Admissible at *
  omega

def partition (ht : Admissible n 0 2 t) : CycleType n where
  parts := ([t.i,t.j,t.l] : List ℕ)
  parts_pos := by
    intro x hx
    simp only [Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold Admissible at ht
    omega
  parts_sum := by
    simpa only [Multiset.sum_coe,List.sum_cons,List.sum_nil,Nat.add_zero,
      ← Nat.add_assoc] using ht.2.2.2.2

theorem multiplicity (ht : Admissible n 0 2 t) (u : ℕ) :
    m (partition ht) u =
     (if u = t.i then 1 else 0) + (if u = t.j then 1 else 0) +
      (if u = t.l then 1 else 0) := by
  simp only [m,partition,Multiset.coe_count,List.count_cons,List.count_nil,beq_iff_eq]
  split_ifs <;> omega

theorem all_nontrivial (ht : Admissible n 0 2 t) :
    nontriv (partition ht) = (partition ht).parts := by
  apply Multiset.filter_eq_self.mpr
  intro x hx
  simp only [partition,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hx
  unfold Admissible at ht
  omega

theorem triple_fee (ht : Admissible n 0 2 t) : kappa (partition ht) = n+3 := by
  rw [kappa,← nontriv_sum,← nontriv_card,all_nontrivial, Nat.Partition.parts_sum]
  simp [partition]

/-- Total score. The value outside the legal comparison set is immaterial. -/
def score (n : ℕ) (t : Triple) :=
  if h : Admissible n 0 2 t then F (representative (partition h)) else 0

theorem score_eq (ht : Admissible n 0 2 t) {z : G n} (he : shape z = partition ht) :
    score n t = F z := by
  rw [score,dif_pos ht]
  exact count_congr ((shape_representative _).trans he.symm)

theorem score_realized (ht : Admissible n 0 2 t) :
    ∃ z : G n, shape z = partition ht ∧
      score n t = Nat.card {p : State n // Named.comm p.1 p.2 = z} :=
  ⟨representative (partition ht),shape_representative _,by rw [score,dif_pos ht,F_card]⟩

theorem parity (ht : Admissible n 0 2 t) : 0 < score n t ↔ n % 2 = 1 := by
  rw [score,dif_pos ht,count_positive,sign_pos_iff,fee,shape_representative,triple_fee]
  omega

theorem even_zero (hn : n%2 = 0) (ht : Admissible n 0 2 t) : score n t = 0 := by
  have he := parity ht
  omega

theorem triple_observation (hn : n%2 = 1) (ht : Admissible n 0 2 t)
    {z : G n} (he : shape z = partition ht) : observation z = (n+3,score n t) := by
  have hk : fee z = n+3 := by rw [fee,he,triple_fee]
  rw [observation,observation_even (by omega : fee z%2 = 0),hk,score_eq ht he]

theorem rival_observation (hn : n%2 = 1) (t : Triple)
    {z : G n} (he : observation z = (n+3,score n t)) :
    F z = score n t ∧ ell (shape z) = m (shape z) 1 + 3 ∧
      2*(m (shape z) 1 + 3) ≤ n - m (shape z) 1 ∧ m (shape z) 1 ≤ (n-6)/3 := by
  have hk : fee z = n+3 := congrArg Prod.fst he
  have hs : N3 (shape z) = score n t := congrArg Prod.snd he
  rw [observation_even (by omega : fee z%2 = 0)] at hs
  exact ⟨hs,rival _ hk⟩

theorem missing (ht : Admissible n 0 2 t) {u : ℕ} (hu : u < t.i) :
    m (partition ht) u = 0 := by
  rw [multiplicity]
  unfold Admissible at ht
  split_ifs <;> omega

theorem first_difference (ht : Admissible n 0 2 t) (hw : Admissible n 0 2 w)
    (hlt : t.i < w.i) : Detect.First (partition ht) (partition hw) t.i := by
  constructor
  · rw [missing hw hlt,multiplicity]
    split_ifs <;> omega
  · intro j hj
    rw [missing ht hj,missing hw (hj.trans hlt)]

theorem aligned_prefix {v : Triple} (ht : Admissible n 0 2 t)
    (hw : Admissible n 0 2 w) (hv : Admissible n 0 2 v)
    (h : w.i ≤ v.i) (u : ℕ) (hu : u < w.i) :
    (m (partition ht) u : ℤ) - m (partition hw) u =
      (m (partition ht) u : ℤ) - m (partition hv) u := by
  rw [missing hw hu,missing hv (hu.trans_le h)]

end Scan
end Reversals
end
