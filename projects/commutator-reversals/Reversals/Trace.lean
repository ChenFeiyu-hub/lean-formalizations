import Reversals.Central
import Reversals.Ratio

/-! # Least degree of a distinguishing trace

The indices are all partitions of n. Their values belong to the same
explicit table as the finite Frobenius identity in Reversals.Model.
-/

noncomputable section
namespace Reversals.Trace
open ShapesData ShapesData.Shapes Young Equiv.Perm Alt Detect Cycles
set_option maxHeartbeats 1500000

variable {n a i : ℕ} {l : Shape} {g h : G n}

theorem layer (hf : Fits n a l) (hp : 1 ≤ n-l.headD 0) (hw : n ≤ 2*l.headD 0) :
    l = first n (n-l.headD 0) ∨ D n (n-l.headD 0 : ℕ) < degree l := by
  cases hf with
  | nil => simp at hp
  | @cons r b c t hr hc ht =>
    simp only [List.headD_cons, Nat.add_sub_cancel_left] at hp hw ⊢
    have hh := Fits.cons hr hc ht
    rcases one_layer ht hp (by omega) with e|hs
    · left
      rw [first,Nat.add_sub_cancel,e]
    right
    have hu : 2*b ≤ r+b := by omega
    have H := eval_D hp hu
    rw [first,Nat.add_sub_cancel] at H
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℤ) (hooks (r::t)))
    rw [degree_mul hh,← H]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hs) (dim_D_pos hp hu)

theorem row_bound (hf : Fits n a l) (hi : 1 ≤ i) (hs : 3*i < n)
    (hw : n < 2*l.headD 0) (hd : l.headD 0+i ≤ n) :
    D n i ≤ degree l ∧ (3*i+1 < n → D n i = degree l → l = first n i) := by
  let j := n-l.headD 0
  have hj : i ≤ j := by dsimp [j]; omega
  have hw' : 2*j < n := by dsimp [j]; omega
  have hb := layer hf (le_trans hi hj) hw.le
  have e : D n j ≤ degree l := by
    rcases hb with he|he
    · exact ((dim_D (le_trans hi hj) hw'.le).symm.trans (congrArg degree he).symm).le
    · exact he.le
  rcases hj.eq_or_lt with h|h
  · rw [h]
    exact ⟨e,fun _ hh => hb.resolve_right (not_lt_of_ge hh.ge)⟩
  · have t := degree_order hi h hw' hs
    exact ⟨t.1.trans e,fun h' hh => False.elim ((lt_of_lt_of_le (t.2 h') e).ne hh)⟩

theorem long_row {x : CycleType n} (hd : First (shape g) (shape h) i)
    (ht : irrep x g ≠ irrep x h) : (rows x).headD 0+i ≤ n := by
  by_contra! he
  apply ht
  apply wide hd
  simpa only [vector,Fin.val_zero,entry_zero] using he

theorem twist_ne {x : CycleType n} (he : sign g = sign h)
    (ht : irrep x g ≠ irrep x h) : irrep (transpose x) g ≠ irrep (transpose x) h := by
  rw [twist_eq,twist_eq,he]
  exact mul_right_injective₀ (by split <;> norm_num) |>.ne ht

theorem bound (hn : n%2=1) (hs : 3*i < n) (he : sign g = sign h)
    (hd : First (shape g) (shape h) i) (x : CycleType n) (ht : irrep x g ≠ irrep x h) :
    D n i ≤ ((natural n).dim x : ℤ) ∧ (3*i+1 < n → D n i = ((natural n).dim x : ℤ) →
    rows x = first n i ∨ rows (transpose x) = first n i) := by
  have hi := hd.positive
  rw [← list_dim]
  by_cases hw : n < 2*(rows x).headD 0
  · have t := row_bound (valid x) hi hs hw (long_row hd ht)
    exact ⟨t.1,fun a b => Or.inl (t.2 a b)⟩
  by_cases hw' : n < 2*(rows x).length
  · have t := row_bound (valid (transpose x)) hi hs
      (by rw [rows_transpose,trans_head (valid x)]; exact hw') (long_row hd (twist_ne he ht))
    have e : degree (rows (transpose x)) = degree (rows x) := by
      rw [rows_transpose,degree_trans (valid x)]
    rw [e] at t
    exact ⟨t.1,fun a b => Or.inr (t.2 a b)⟩
  have hc := central (valid x) (by omega) (by omega)
  rw [floorBound,if_pos hn,centre,show 2*(n/2)+1=n by omega] at hc
  by_cases hc' : i < n/2
  · have t := degree_order hi hc' (by omega) hs
    exact ⟨t.1.trans hc,fun h' hh => False.elim ((lt_of_lt_of_le (t.2 h') hc).ne hh)⟩
  · have hij : i=n/2 := by omega
    rw [hij]
    exact ⟨hc,by omega⟩

theorem attain (hd : First (shape g) (shape h) i)
    {x : CycleType n} (hx : rows x = first n i) :
    irrep x g ≠ irrep x h ∧ D n i = ((natural n).dim x : ℤ) := by
  constructor
  · intro ht
    have hz := first_sign hd hx
    rw [ht,sub_self] at hz
    have hh := sub_eq_zero.mp hz.symm
    exact hd.diff (by exact_mod_cast hh)
  · rw [← list_dim,hx,dim_D hd.positive hd.half]

/-- The weak conclusion includes the boundary 3i = n - 1. -/
theorem least (hn : n%2=1) (hs : 3*i < n) (he : sign g = sign h)
    (hd : First (shape g) (shape h) i) :
    IsLeast {d : ℤ | ∃ x : CycleType n, irrep x g ≠ irrep x h ∧
        d = ((natural n).dim x : ℤ)} (D n i) := by
  refine ⟨⟨partition (first_valid hd.positive hd.half),attain hd (rows_partition _)⟩,?_⟩
  rintro d ⟨x,ht,rfl⟩
  exact (bound hn hs he hd x ht).1

theorem minimizers (hn : n%2=1) (hs : 3*i+1 < n) (he : sign g = sign h)
    (hd : First (shape g) (shape h) i) (x : CycleType n) :
    irrep x g ≠ irrep x h ∧ D n i = ((natural n).dim x : ℤ) ↔
      rows x = first n i ∨ rows (transpose x) = first n i := by
  constructor
  · exact fun ⟨ht,hb⟩ => (bound hn (by omega) he hd x ht).2 hs hb
  rintro (hx|hx)
  · exact attain hd hx
  have t := attain hd hx
  have ht := twist_ne he t.1
  rw [transpose_transpose] at ht
  refine ⟨ht,?_⟩
  rw [t.2,← list_dim,← list_dim,rows_transpose,degree_trans (valid x)]

end Reversals.Trace
end
