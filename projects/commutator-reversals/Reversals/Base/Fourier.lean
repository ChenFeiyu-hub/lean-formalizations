import Reversals.Base.Counts
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic.FieldSimp

/-! # The commutator identity for a character table and Schur orthogonality -/

set_option autoImplicit false

namespace Reversals.Path
open Named Finset
variable {n : ℕ} {R : Type} [CommSemiring R]

def conv (f g : G n → R) (z : G n) := ∑ a, f a * g (a⁻¹*z)

end Reversals.Path

namespace Reversals
namespace Path
open Named Equiv Equiv.Perm Finset
variable {n : ℕ} {R : Type} [CommSemiring R]

def Central (f : G n → R) := ∀ k z, f (k*z*k⁻¹) = f z

end Path

end Reversals

noncomputable section
namespace Reversals
open Named Path Finset Equiv Equiv.Perm

def groupOrder (K : Type) [Field K] (n : ℕ) : K := Fintype.card (G n)
variable {K : Type} [Field K] {n : ℕ}

theorem groupOrder_eq : groupOrder K n = (n.factorial : K) := by
  simp [groupOrder,G,Fintype.card_perm]

theorem order_ne [CharZero K] : groupOrder K n ≠ 0 := by
  rw [groupOrder_eq]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

structure Table (K : Type) [Field K] (n : ℕ) where
  χ : CycleType n → G n → K
  central : ∀ i, Central (χ i)
  nonzero : ∀ i, χ i 1 ≠ 0
  ortho : ∀ i j, ∑ v, χ i v * χ j v⁻¹ = if i = j then groupOrder K n else 0
  average : ∀ i x y, (∑ g, χ i (g*x*g⁻¹*y)) =
    groupOrder K n / χ i 1 * χ i x * χ i y

namespace Table
variable (A : Table K n)

def degree (i : CycleType n) := A.χ i 1
def H (i : CycleType n) := groupOrder K n / A.degree i

theorem χ_shape (i : CycleType n) {g h : G n} (he : shape g = shape h) :
    A.χ i g = A.χ i h := by
  obtain ⟨k,rfl⟩ := isConj_iff.mp ((shape_eq_iff _ _).mp he)
  exact (A.central i k g).symm

theorem χ_inv (i : CycleType n) (g : G n) : A.χ i g⁻¹ = A.χ i g :=
  A.χ_shape i (shape_inv g)

def rows : Matrix (CycleType n) (CycleType n) K := fun i j => A.χ i (representative j)
def dual : Matrix (CycleType n) (CycleType n) K :=
  fun j i => (∑ g, if shape g = j then A.χ i g⁻¹ else 0) / groupOrder K n

theorem rows_dual [CharZero K] : A.rows * A.dual = 1 := by
  ext i k
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [rows,dual,← mul_div_assoc]
  simp only [div_eq_mul_inv,← sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  have he (g : G n) : (∑ j, A.χ i (representative j) *
      (if shape g = j then A.χ k g⁻¹ else 0)) = A.χ i g * A.χ k g⁻¹ := by
    simp [mul_ite,A.χ_shape i (shape_representative (shape g))]
  simp_rw [he]
  rw [A.ortho,← div_eq_mul_inv]
  by_cases h : i = k <;> simp [h,order_ne]

theorem dual_rows [CharZero K] : A.dual * A.rows = 1 := Matrix.mul_eq_one_comm.mp A.rows_dual

theorem shape_one_iff (g : G n) : shape g = shape (1 : G n) ↔ g = 1 := by
  rw [shape_eq_iff,isConj_iff_cycleType_eq,cycleType_one,cycleType_eq_zero]

theorem dual_one (i : CycleType n) :
    A.dual (shape 1) i = A.degree i / groupOrder K n := by
  simp [dual,degree,shape_one_iff]

theorem delta [CharZero K] (g : G n) : (if g = 1 then (1:K) else 0) =
    ∑ i, (A.degree i / groupOrder K n)*A.χ i g := by
  have h := congrArg (fun m : Matrix (CycleType n) (CycleType n) K =>
    m (shape 1) (shape g)) A.dual_rows
  dsimp only at h
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  simp_rw [A.dual_one,rows] at h
  simp only [eq_comm (a:=shape 1),shape_one_iff] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [A.χ_shape i (shape_representative (shape g))]

theorem central_average (i : CycleType n) (f : G n → K) (hf : Central f) (z : G n) :
    (groupOrder K n) * conv f (A.χ i) z =
      ∑ v, f v * (∑ k, A.χ i (k*v⁻¹*k⁻¹*z)) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have he (k : G n) : (∑ v, f v * A.χ i (k*v⁻¹*k⁻¹*z)) = conv f (A.χ i) z := by
    apply Fintype.sum_equiv (MulAut.conj k).toEquiv
    intro v
    change f v * _ = f (k*v*k⁻¹) * A.χ i ((k*v*k⁻¹)⁻¹*z)
    rw [hf,show (k*v*k⁻¹)⁻¹ = k*v⁻¹*k⁻¹ by group]
  simp_rw [he]
  simp [groupOrder]

theorem central_action [CharZero K] (i : CycleType n) (f : G n → K) (hf : Central f) (z : G n) :
    conv f (A.χ i) z = ((∑ v, f v * A.χ i v⁻¹) / A.degree i) * A.χ i z := by
  apply mul_left_cancel₀ (order_ne (K:=K) (n:=n))
  rw [A.central_average i f hf]
  simp_rw [A.average]
  rw [div_eq_mul_inv (∑ v, f v * A.χ i v⁻¹),sum_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro v _
  unfold degree
  ring

theorem character_conv [CharZero K] (i j : CycleType n) (z : G n) :
    conv (A.χ i) (A.χ j) z = if i = j then A.H j * A.χ j z else 0 := by
  rw [A.central_action j _ (A.central i),A.ortho]
  by_cases h : i = j <;> simp [h,H]

end Table
end Reversals
end

noncomputable section
namespace Reversals
open CategoryTheory Named Finset
namespace Schur
variable {K : Type} [Field K] {n : ℕ} (V : FDRep K (G n))

def norm (x : G n) : Module.End K V := ∑ k : G n, V.ρ (k*x*k⁻¹)

theorem norm_commutes (x g : G n) : norm V x * V.ρ g = V.ρ g * norm V x := by
  rw [norm,sum_mul,mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft g).symm
  intro k
  rw [← map_mul,← map_mul]
  congr 1
  change k*x*k⁻¹*g = g*(g⁻¹*k*x*(g⁻¹*k)⁻¹)
  group

theorem trace_norm (x : G n) : LinearMap.trace K V (norm V x) =
    groupOrder K n * V.character x := by
  rw [norm,map_sum]
  change ∑ k, V.character (k*x*k⁻¹) = _
  simp [groupOrder]

end Schur

end Reversals
end

noncomputable section
namespace Reversals.Virtual
open LinearMap
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {n : ℕ}

theorem inverse (f : V →ₗ[K] W) : ∃ u : W →ₗ[K] V, ∀ x, f (u (f x)) = f x := by
  obtain ⟨i,hi⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨j,hj⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨i.comp j,?_⟩
  intro x
  have e1 : j (f x) = f.rangeRestrict x := DFunLike.congr_fun hj (f.rangeRestrict x)
  rw [LinearMap.comp_apply,e1]
  exact congrArg Subtype.val (DFunLike.congr_fun hi (f.rangeRestrict x))

def Stable (ρ : Representation K (G n) V) (P : V →ₗ[K] V) :=
  (∀ g x, P (ρ g (P x)) = ρ g (P x)) ∨ (∀ g x, P (ρ g (P x)) = P (ρ g x))

def projected (ρ : Representation K (G n) V) (P : V →ₗ[K] V)
    (hp : ∀ x, P (P x) = P x) (hs : Stable ρ P) :
    Representation K (G n) (LinearMap.range P) where
  toFun g := (LinearMap.rangeRestrict P).comp ((ρ g).comp (LinearMap.range P).subtype)
  map_one' := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change P (ρ 1 (P x)) = P x
    rw [map_one]; exact hp x
  map_mul' g h := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change P (ρ (g*h) (P x)) = P (ρ g (P (ρ h (P x))))
    rw [map_mul,Module.End.mul_apply]
    rcases hs with he|he
    · rw [he h x]
    · rw [he g (ρ h (P x))]

theorem trace_projected [Module.Finite K V] (ρ : Representation K (G n) V) (P : V →ₗ[K] V)
    (hp : ∀ x, P (P x) = P x) (hs : Stable ρ P) (g : G n) :
    (FDRep.of (projected ρ P hp hs)).character g = trace K V (P.comp (ρ g)) := by
  change trace K (LinearMap.range P) ((LinearMap.rangeRestrict P).comp ((ρ g).comp (LinearMap.range P).subtype)) = _
  rw [trace_comp_comm',trace_comp_comm' (ρ g) P]
  rfl

theorem cancel {A B : FDRep K (G n)} (f : A →ₗ[K] B) (hne : f ≠ 0)
    (hf : ∀ g x, f (A.ρ g x) = B.ρ g (f x)) :
    ∃ X Y : FDRep K (G n), X.character - Y.character = A.character - B.character ∧
      Module.finrank K X + Module.finrank K Y < Module.finrank K A + Module.finrank K B := by
  obtain ⟨u,hu⟩ := inverse f
  let P : A →ₗ[K] A := LinearMap.id - u.comp f
  let Q : B →ₗ[K] B := LinearMap.id - f.comp u
  have hfP (x : A) : f (P x) = 0 := by simp [P,hu]
  have hQf (x : A) : Q (f x) = 0 := by simp [Q,hu]
  have hp (x : A) : P (P x) = P x := by
    change P x - u (f (P x)) = _
    rw [hfP,map_zero,sub_zero]
  have hq (y : B) : Q (Q y) = Q y := by
    change Q (y - f (u y)) = _
    rw [map_sub,hQf,sub_zero]
  have hs : Stable A.ρ P := by
    left
    intro g x
    change A.ρ g (P x) - u (f (A.ρ g (P x))) = _
    rw [hf,hfP,map_zero,map_zero,sub_zero]
  have ht : Stable B.ρ Q := by
    right
    intro g y
    change Q (B.ρ g (y - f (u y))) = _
    rw [map_sub,← hf,map_sub,hQf,sub_zero]
  have hr : (LinearMap.range P) ≠ ⊤ := by
    intro he
    apply hne
    ext x
    obtain ⟨z,rfl⟩ := show x ∈ (LinearMap.range P) from he.symm ▸ Submodule.mem_top
    exact hfP z
  refine ⟨FDRep.of (projected A.ρ P hp hs),FDRep.of (projected B.ρ Q hq ht),?_,
    Nat.add_lt_add_of_lt_of_le (Submodule.finrank_lt hr) (LinearMap.range Q).finrank_le⟩
  funext g
  simp only [Pi.sub_apply,trace_projected]
  have he : f.comp (A.ρ g) = (B.ρ g).comp f := LinearMap.ext (hf g)
  have htr : trace K A ((u.comp f).comp (A.ρ g)) = trace K B ((f.comp u).comp (B.ρ g)) := by
    rw [comp_assoc,he,← comp_assoc,trace_comp_comm',comp_assoc]
  simp only [P,Q,sub_comp,id_comp,map_sub,htr,FDRep.character]
  abel

end Reversals.Virtual
end

noncomputable section
namespace Reversals.Virtual
open CategoryTheory Module Representation Finset
variable {K : Type} [Field K] {n : ℕ}

abbrev ClassFun (K : Type) (n : ℕ) := G n → K

def IsVirtual (x : ClassFun K n) := ∃ V W : FDRep K (G n), x = V.character - W.character

def plus (V W : FDRep K (G n)) : FDRep K (G n) := FDRep.of
  (show Representation K (G n) (V × W) from {
    toFun := fun g => LinearMap.prodMap (V.ρ g) (W.ρ g)
    map_one' := by rw [map_one,map_one]; rfl
    map_mul' := by intro g h; rw [map_mul,map_mul,LinearMap.prodMap_mul] })

theorem plus_eq (V W : FDRep K (G n)) : (plus V W).character = V.character + W.character := by
  funext g
  exact LinearMap.trace_prodMap' (V.ρ g) (W.ρ g)

theorem zero : IsVirtual (0 : ClassFun K n) := by
  let T := FDRep.of (1 : G n →* Module.End K K)
  exact ⟨T,T,(sub_self _).symm⟩

theorem character (V : FDRep K (G n)) : IsVirtual V.character := by
  exact ⟨plus V V,V,by rw [plus_eq,add_sub_cancel_right]⟩

theorem negative {x : ClassFun K n} (hx : IsVirtual x) : IsVirtual (-x) := by
  obtain ⟨V,W,rfl⟩ := hx
  exact ⟨W,V,neg_sub _ _⟩

theorem add {x y : ClassFun K n} (hx : IsVirtual x) (hy : IsVirtual y) : IsVirtual (x+y) := by
  obtain ⟨V,W,rfl⟩ := hx
  obtain ⟨U,T,rfl⟩ := hy
  exact ⟨plus V U,plus W T,by rw [plus_eq,plus_eq]; abel⟩

theorem sum_virtual {I : Type} {s : Finset I} (x : I → ClassFun K n)
    (hx : ∀ i ∈ s, IsVirtual (x i)) : IsVirtual (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (K:=K) (n:=n))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact add (hx i (mem_insert_self _ _)) (ih (fun j hj => hx j (mem_insert_of_mem hj)))

theorem inv_eq (V : FDRep K (G n)) (g : G n) : V.character g⁻¹ = V.character g := by
  obtain ⟨t,he⟩ := isConj_iff.mp ((shape_eq_iff _ _).mp (shape_inv g))
  exact ((V.char_conj _ _).symm.trans (congrArg V.character he))

theorem central {x : ClassFun K n} (hx : IsVirtual x) : Path.Central x := by
  obtain ⟨V,W,rfl⟩ := hx
  intro g h
  simp

def pair (x y : ClassFun K n) := (groupOrder K n)⁻¹ * ∑ g, x g * y g

theorem comm (x y : ClassFun K n) : pair x y = pair y x := by
  unfold pair
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sub_left (x y z : ClassFun K n) : pair (x-y) z = pair x z - pair y z := by
  simp [pair,sub_mul,sum_sub_distrib,mul_sub]

theorem sub_right (x y z : ClassFun K n) : pair x (y-z) = pair x y - pair x z := by
  simp [pair,mul_sub,sum_sub_distrib]

theorem hom_rank [CharZero K] (V W : FDRep K (G n)) :
    pair V.character W.character = (finrank K (V ⟶ W) : K) := by
  letI : Invertible (Fintype.card (G n) : K) := invertibleOfNonzero (order_ne (K:=K) (n:=n))
  have h := FDRep.average_char_eq_finrank_invariants (FDRep.of (linHom V.ρ W.ρ))
  rw [smul_eq_mul,invOf_eq_inv] at h
  simp only [FDRep.char_linHom,inv_eq] at h
  rw [← (linHom.invariantsEquivFDRepHom V W).finrank_eq]
  exact h

theorem drop (V W : FDRep K (G n)) (u : V ⟶ W) (hne : u ≠ 0) :
    ∃ X Y : FDRep K (G n), X.character - Y.character = V.character - W.character ∧
      finrank K X + finrank K Y < finrank K V + finrank K W := by
  apply cancel u.hom.hom
  · intro he
    apply hne
    ext x
    exact DFunLike.congr_fun he x
  · intro g x
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (u.comm g)) x

theorem minimal {x : ClassFun K n} (hx : IsVirtual x) :
    ∃ V W : FDRep K (G n), x = V.character - W.character ∧ finrank K (V ⟶ W) = 0 := by
  classical
  have he : ∃ d : ℕ, ∃ V W : FDRep K (G n),
      x = V.character - W.character ∧ finrank K V + finrank K W = d := by
    obtain ⟨V,W,hh⟩ := hx
    exact ⟨_,V,W,hh,rfl⟩
  obtain ⟨V,W,hx',hd⟩ := Nat.find_spec he
  refine ⟨V,W,hx',Module.finrank_zero_iff.mpr ⟨?_⟩⟩
  have hz (u : V ⟶ W) : u = 0 := by
    by_contra hn
    obtain ⟨X,Y,he',hlt⟩ := drop V W u hn
    exact Nat.find_min he (hlt.trans_eq hd) ⟨X,Y,hx'.trans he'.symm,rfl⟩
  exact fun u v => (hz u).trans (hz v).symm

end Reversals.Virtual
end

noncomputable section
namespace Reversals.Table
open Path Named Finset
variable {K : Type} [Field K] {n : ℕ} (A : Table K n)

theorem comm_sum [CharZero K] (i : CycleType n) (z : G n) :
    (∑ p : State n, A.χ i (Named.comm p.1 p.2 * z)) =
    A.H i ^ 2 * A.χ i z := by
  rw [Fintype.sum_prod_type,sum_comm]
  have he (h : G n) :
      (∑ g, A.χ i (Named.comm g h * z)) = A.H i * (A.χ i h * A.χ i (h⁻¹*z)) := by
    simp only [Named.comm,mul_assoc ( _ * h * _ : G n) h⁻¹ z]
    rw [A.average,H,degree,mul_assoc]
  simp_rw [he]
  rw [← mul_sum]
  change A.H i * conv (A.χ i) (A.χ i) z = _
  rw [A.character_conv,if_pos rfl,sq,mul_assoc]

theorem comm_fiber_delta (z : G n) :
    (F z : K) = ∑ p : State n, if Named.comm p.1 p.2 * z⁻¹ = 1 then 1 else 0 := by
  simp [F,mul_inv_eq_one]

theorem frobenius [CharZero K] (z : G n) :
    (F z : K) = ∑ i, A.H i * A.χ i z := by
  rw [comm_fiber_delta]
  simp_rw [A.delta]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,A.comm_sum,A.χ_inv]
  unfold H degree
  have hn := A.nonzero i
  have hg := order_ne (K:=K) (n:=n)
  field_simp
  ring

end Reversals.Table
end

noncomputable section
namespace Reversals.Detect
open Finset Equiv.Perm Named
variable {K : Type} [Field K] {n : ℕ}

structure Spectrum (K : Type) [Field K] (n : ℕ) extends Table K n where
  dim : CycleType n → ℕ
  deg : ∀ i, toTable.degree i = (dim i : K)

end Reversals.Detect
end

noncomputable section
namespace Reversals.Virtual
open CategoryTheory Module Finset
variable {K : Type} [Field K] {n : ℕ}

theorem id_ne {V : FDRep K (G n)} (h : finrank K (V ⟶ V) = 1) : 𝟙 V ≠ 0 := by
  intro he
  have hz (u : V ⟶ V) : u = 0 := by rw [← Category.id_comp u,he]; simp
  have h0 : finrank K (V ⟶ V) = 0 :=
    Module.finrank_zero_iff.mpr ⟨fun u v => (hz u).trans (hz v).symm⟩
  omega

theorem vanishes {V : FDRep K (G n)} (h : finrank K (V ⟶ V) = 0) : V.character = 0 := by
  haveI := (Module.finrank_zero_iff.mp h)
  have he : (𝟙 V : V ⟶ V) = 0 := Subsingleton.elim _ _
  have hz : (1 : Module.End K V) = 0 := congrArg (fun u : V ⟶ V => u.hom.hom) he
  funext g
  have hu : V.ρ g = 0 := by rw [← one_mul (V.ρ g),hz,zero_mul]
  simp [FDRep.character,hu]

theorem unit_row [CharZero K] {x : ClassFun K n} (hx : IsVirtual x) (hn : pair x x = 1) :
    ∃ V : FDRep K (G n), finrank K (V ⟶ V) = 1 ∧ (x = V.character ∨ x = -V.character) := by
  obtain ⟨V,W,hv,ho⟩ := minimal hx
  rw [hv,sub_left,sub_right,sub_right,comm W.character V.character,
    hom_rank,hom_rank,hom_rank,ho,Nat.cast_zero,sub_zero,zero_sub,sub_neg_eq_add] at hn
  have h : finrank K (V ⟶ V) + finrank K (W ⟶ W) = 1 := by exact_mod_cast hn
  by_cases he : finrank K (V ⟶ V) = 0
  · exact ⟨W,by omega,Or.inr (by rw [hv,vanishes he,zero_sub])⟩
  have hw : finrank K (W ⟶ W) = 0 := by omega
  exact ⟨V,by omega,Or.inl (by rw [hv,vanishes hw,sub_zero])⟩

theorem positive_row {x : ClassFun ℝ n} (hx : IsVirtual x) (hn : pair x x = 1)
    (hd : 0 < x 1) :
    ∃ V : FDRep ℝ (G n), finrank ℝ (V ⟶ V) = 1 ∧ x = V.character := by
  obtain ⟨V,hv,ha|ha⟩ := unit_row hx hn
  · exact ⟨V,hv,ha⟩
  rw [ha,Pi.neg_apply,FDRep.char_one] at hd
  have ht : 0 ≤ (finrank ℝ V:ℝ) := Nat.cast_nonneg _
  linarith

theorem deg_ne [CharZero K] {V : FDRep K (G n)} (h : finrank K (V ⟶ V) = 1) :
    V.character 1 ≠ 0 := by
  rw [FDRep.char_one,Nat.cast_ne_zero]
  intro he
  apply id_ne h
  ext x
  change (x : V) = 0
  exact @Subsingleton.elim V (Module.finrank_zero_iff.mp he) x 0

theorem scalar {V : FDRep K (G n)} (h : finrank K (V ⟶ V) = 1)
    (L : Module.End K V) (hc : ∀ g, L * V.ρ g = V.ρ g * L) :
    ∃ c : K, L = c • (1 : Module.End K V) := by
  let f : V ⟶ V := ⟨ModuleCat.ofHom L, fun g => ModuleCat.hom_ext_iff.mpr (hc g)⟩
  obtain ⟨c,he⟩ := (finrank_eq_one_iff_of_nonzero' _ (id_ne h)).mp h f
  exact ⟨c,congrArg (fun w : V ⟶ V => w.hom.hom) he.symm⟩

theorem average [CharZero K] {V : FDRep K (G n)} (h : finrank K (V ⟶ V) = 1)
    (x y : G n) :
    ∑ g, V.character (g*x*g⁻¹*y) = groupOrder K n / V.character 1 *
      V.character x * V.character y := by
  obtain ⟨c,hc⟩ := scalar h _ (Schur.norm_commutes V x)
  have ht := Schur.trace_norm V x
  rw [hc,map_smul,smul_eq_mul,LinearMap.trace_one,← FDRep.char_one] at ht
  have he : c = groupOrder K n / V.character 1 * V.character x := by
    rw [div_mul_eq_mul_div,eq_div_iff (deg_ne h),ht]
  simp only [FDRep.character,map_mul _ (_*_*_) y,← map_sum,← sum_mul]
  change LinearMap.trace K V (Schur.norm V x * V.ρ y) = _
  rw [hc,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,he]
  rfl

theorem brackets {x y : ClassFun K n} [CharZero K] (hy : IsVirtual y) :
    ∑ g, x g * y g⁻¹ = groupOrder K n * pair x y := by
  obtain ⟨V,W,rfl⟩ := hy
  simp only [pair,Pi.sub_apply,inv_eq]
  rw [mul_inv_cancel_left₀ order_ne]

def table (χ : CycleType n → ClassFun ℝ n) (hv : ∀ i, IsVirtual (χ i))
    (ho : ∀ i j, pair (χ i) (χ j) = if i = j then 1 else 0)
    (hp : ∀ i, 0 < χ i 1) : Table ℝ n where
  χ := χ
  central i := central (hv i)
  nonzero i := (hp i).ne'
  ortho i j := by rw [brackets (hv j),ho]; split <;> simp
  average i := by
    obtain ⟨V,hv',he⟩ := positive_row (hv i) (by simp [ho]) (hp i)
    rw [he]
    exact average hv'

def spectrum (χ : CycleType n → ClassFun ℝ n) (hv : ∀ i, IsVirtual (χ i))
    (ho : ∀ i j, pair (χ i) (χ j) = if i = j then 1 else 0)
    (hp : ∀ i, 0 < χ i 1) : Detect.Spectrum ℝ n where
  toTable := table χ hv ho hp
  dim i := finrank ℝ (positive_row (hv i) (by simp [ho]) (hp i)).choose
  deg i := by
    let h := positive_row (hv i) (by simp [ho]) (hp i)
    exact (congrFun h.choose_spec.2 _).trans (FDRep.char_one _)

end Reversals.Virtual
end
