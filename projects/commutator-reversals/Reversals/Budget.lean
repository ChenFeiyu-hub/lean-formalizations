import Reversals.Cutoff
import Reversals.Trace

/-! # The character dimension budget at every odd degree -/

noncomputable section
namespace Reversals.Cutoff
open Scan ShapesData Young Alt
set_option maxHeartbeats 900000
variable {n t u : ℕ} {b : ℤ}

/-- For length zero the lower binomial index is -1, with value zero.
Only positive lengths enter the two-row trace lemma. -/
def dimension (n t : ℕ) : ℤ :=
  if t = 0 then 1 else (n.choose t : ℤ) - n.choose (t-1)

@[simp] theorem zero (n : ℕ) : dimension n 0 = 1 := if_pos rfl

theorem positive_index (ht : 1 ≤ t) : dimension n t = D n t := by
  rw [dimension,if_neg (by omega),D,bin,bin]
  simp only [Int.toNat_natCast,show ((t:ℤ)-1).toNat = t-1 by omega,pascal_eq]

theorem increasing (ht : 1 ≤ t) (hle : t ≤ u) (hn : 3*u < n) :
    dimension n t ≤ dimension n u := by
  rcases hle.eq_or_lt with h|h
  · rw [h]
  rw [positive_index ht,positive_index (show 1 ≤ u by omega)]
  exact (Trace.degree_order ht h (by omega : 2*u < n) (by omega)).1

def traceView (n : ℕ) (b : ℤ) (t : ℕ)
    (x : {x : CycleType n // ((natural n).dim x : ℤ) ≤ b}) : ℝ :=
  irrep x.val (opponent n t)

theorem even_opponent (ho : n%2=1) (ht : 2 ≤ t) (hn : 3*t<n) :
    Equiv.Perm.sign (opponent n t) = 1 := by
  rw [sign_pos_iff,fee,shape_at ht hn,triple_fee]
  omega

theorem separated (ho : n%2=1) (ht : 2 ≤ t) (hlt : t < u) (hn : 3*u < n) :
    traceView n b t ≠ traceView n b u ↔ dimension n t ≤ b := by
  have e := (even_opponent ho ht (by omega)).trans (even_opponent ho (by omega) hn).symm
  have hd := Trace.least ho (by omega : 3*t<n) e (first ht hlt hn)
  rw [positive_index (by omega : 1 ≤ t)]
  constructor
  · intro h
    by_contra h'
    apply h
    funext x
    by_contra hx
    exact h' (le_trans (hd.2 ⟨x.val,hx,rfl⟩) x.property)
  · intro h he
    obtain ⟨x,hx,heq⟩ := hd.1
    exact hx (congrFun he ⟨x,heq ▸ h⟩)

theorem dimension_pos (n : ℕ) : 1 ≤ dimension n (J n) := by
  rcases last_change n with he|he
  · rw [he,zero]
  have ht := he.bounds
  have hp : 1 ≤ J n := by omega
  rw [positive_index hp]
  have := dim_D_pos hp (by omega : 2 * J n ≤ n)
  omega

theorem sufficient_dim (ho : n%2=1) (hb : 1 ≤ b) :
    Solves n (traceView n b) ↔ dimension n (J n) ≤ b := by
  rw [criterion _ (fun t => dimension n t ≤ b)
    (fun _ _ ht h h' hv => le_trans (increasing (by omega) h h') hv)
    (fun _ _ ht h h' => separated ho ht h h')]
  constructor
  · intro h
    rcases last_change n with he|he
    · rwa [he,zero]
    exact h _ he
  intro h t ht
  have ht' := ht.bounds
  have hj := ht.le
  have hcap := bound n
  exact (increasing (by omega) hj (by omega : 3*J n < n)).trans h

/-- Any number of ordinary irreducible traces is allowed, subject to
the dimension bound. Both the lower bound and attainability are exact. -/
theorem least_dim (ho : n%2=1) :
    IsLeast {b : ℤ | 1 ≤ b ∧ Solves n (traceView n b)} (dimension n (J n)) :=
  ⟨⟨dimension_pos _,(sufficient_dim ho (dimension_pos _)).mpr le_rfl⟩,
    fun _ h => (sufficient_dim ho h.1).mp h.2⟩

end Reversals.Cutoff
end
