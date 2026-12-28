import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.Partition
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cycle type, the three-step statistic and commutator fibres -/

set_option autoImplicit false

namespace Reversals

abbrev CycleType (n : ℕ) := Nat.Partition n
variable {n : ℕ} (x y : CycleType n)

def m (d : ℕ) := x.parts.count d

@[simp] theorem m_pos_iff (d : ℕ) : 0 < m x d ↔ d ∈ x.parts := Multiset.count_pos

@[simp] theorem m_zero : m x 0 = 0 := by
  by_contra! h
  have h0 := x.parts_pos ((m_pos_iff x 0).mp (by omega))
  omega

theorem ext_m {x y : CycleType n} (h : ∀ d, m x d = m y d) : x = y :=
  Nat.Partition.ext (Multiset.ext.mpr h)

def lengths (k : ℕ) : Finset ℕ := x.parts.toFinset.filter (k ≤ ·)

theorem mem_lengths {k d : ℕ} : d ∈ lengths x k ↔ 0 < m x d ∧ k ≤ d := by
  simp [lengths]

def moment (k p : ℕ) := ∑ d ∈ lengths x k, d ^ p * m x d

theorem moment_step (k p : ℕ) :
    moment x k p = k ^ p * m x k + moment x (k+1) p := by
  unfold moment
  by_cases h : 0 < m x k
  · have he : lengths x k = insert k (lengths x (k+1)) := by
      ext d
      rw [Finset.mem_insert, mem_lengths, mem_lengths]
      by_cases hd : d = k
      · subst d; simp [h]
      · omega
    rw [he, Finset.sum_insert]
    simp [mem_lengths]
  · have he : lengths x k = lengths x (k+1) := by
      ext d
      rw [mem_lengths, mem_lengths]
      by_cases hd : d = k
      · subst d; simp [h]
      · omega
    have hz : m x k = 0 := by omega
    simp [he, hz]

theorem total : (∑ d ∈ x.parts.toFinset, d * m x d) = n := by
  simpa [m, smul_eq_mul, mul_comm, x.parts_sum] using
    (Finset.sum_multiset_map_count x.parts id).symm

theorem total_one : moment x 1 1 = n := by
  have he : lengths x 1 = x.parts.toFinset :=
    Finset.filter_true_of_mem fun _ hd => x.parts_pos (Multiset.mem_toFinset.mp hd)
  simpa [moment, he] using total x

def s := moment x 2 1
def ell := moment x 2 0

def kappa := s x + ell x

theorem fixed_add_support : m x 1 + s x = n := by
  simpa [s, total_one] using (moment_step x 1 1).symm

theorem fixed_of_support {x y : CycleType n} (hs : s x = s y) : m x 1 = m y 1 := by
  have hx := fixed_add_support x
  have hy := fixed_add_support y
  omega

end Reversals

namespace Reversals
open Equiv Equiv.Perm

variable {n : ℕ}

abbrev G (n : ℕ) := Perm (Fin n)

def nontriv (x : CycleType n) : Multiset ℕ := x.parts.filter (2 ≤ ·)

theorem nontriv_m (x : CycleType n) {d : ℕ} (hd : 2 ≤ d) :
    (nontriv x).count d = m x d := by simp [nontriv, m, Multiset.count_filter, hd]

theorem nontriv_sum (x : CycleType n) : (nontriv x).sum = s x := by
  have h := Finset.sum_multiset_map_count (nontriv x) id
  rw [Multiset.map_id] at h
  simp only [id_eq, smul_eq_mul] at h
  rw [h]
  have he : (nontriv x).toFinset = lengths x 2 := Multiset.toFinset_filter _ _
  rw [he]
  apply Finset.sum_congr rfl
  intro d hd
  rw [nontriv_m _ ((mem_lengths _).mp hd).2]
  simp [mul_comm]

theorem nontriv_card (x : CycleType n) : (nontriv x).card = ell x := by
  rw [← Multiset.toFinset_sum_count_eq]
  have he : (nontriv x).toFinset = lengths x 2 := Multiset.toFinset_filter _ _
  rw [he]
  apply Finset.sum_congr rfl
  intro d hd
  rw [nontriv_m _ ((mem_lengths _).mp hd).2]
  simp

theorem nontriv_injective : Function.Injective (nontriv (n:=n)) := by
  intro x y h
  have hs : s x = s y := by rw [← nontriv_sum, ← nontriv_sum, h]
  apply ext_m
  intro d
  by_cases hd : 2 ≤ d
  · rw [← nontriv_m _ hd, ← nontriv_m _ hd, h]
  · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · simp
    · exact fixed_of_support hs

def shape (g : G n) : CycleType n :=
  ⟨g.partition.parts, g.partition.parts_pos, by simpa using g.partition.parts_sum⟩

@[simp] theorem nontriv_shape (g : G n) : nontriv (shape g) = g.cycleType :=
  filter_parts_partition_eq_cycleType

theorem shape_surjective : Function.Surjective (shape (n:=n)) := by
  intro x
  have hf := fixed_add_support x
  obtain ⟨g,hg⟩ := (exists_with_cycleType_iff (Fin n) (m := nontriv x)).mpr
    ⟨by rw [Fintype.card_fin, nontriv_sum]; omega,
     fun _ hd => (Multiset.mem_filter.mp hd).2⟩
  exact ⟨g,nontriv_injective ((nontriv_shape g).trans hg)⟩

noncomputable def representative (x : CycleType n) : G n :=
  (shape_surjective x).choose

@[simp] theorem shape_representative (x : CycleType n) : shape (representative x) = x :=
  (shape_surjective x).choose_spec

theorem shape_eq_iff (g h : G n) : shape g = shape h ↔ IsConj g h := by
  rw [← nontriv_injective.eq_iff, nontriv_shape, nontriv_shape, isConj_iff_cycleType_eq]

@[simp] theorem shape_conj (g h : G n) : shape (g*h*g⁻¹) = shape h :=
  (shape_eq_iff h _).mpr (isConj_iff.mpr ⟨g,rfl⟩) |>.symm

@[simp] theorem shape_inv (g : G n) : shape g⁻¹ = shape g := by
  apply nontriv_injective
  simp

def fee (g : G n) := kappa (shape g)

theorem fee_cycle (g : G n) : fee g = g.cycleType.sum + g.cycleType.card := by
  rw [fee,kappa, ← nontriv_sum, ← nontriv_card, nontriv_shape]

theorem fee_support (g : G n) : fee g = g.support.card + g.cycleType.card := by
  rw [fee_cycle, sum_cycleType]

@[simp] theorem fee_conj (g h : G n) : fee (g*h*g⁻¹) = fee h := by simp [fee]
@[simp] theorem fee_inv (g : G n) : fee g⁻¹ = fee g := by simp [fee]
@[simp] theorem fee_one : fee (1 : G n) = 0 := by simp [fee_cycle]
@[simp] theorem fee_eq_zero (g : G n) : fee g = 0 ↔ g = 1 := by
  rw [fee_support]
  constructor
  · intro h
    exact card_support_eq_zero.mp (by omega)
  · rintro rfl
    simp

theorem fee_ge_three {g : G n} (h : g ≠ 1) : 3 ≤ fee g := by
  have h1 := two_le_card_support_of_ne_one h
  have h2 := card_cycleType_pos.mpr h
  rw [fee_support]
  omega

theorem fee_eq_three (g : G n) : fee g = 3 ↔ g.IsSwap := by
  constructor
  · intro h
    have hg : g ≠ 1 := by rintro rfl; simp at h
    have h1 := two_le_card_support_of_ne_one hg
    have h2 := card_cycleType_pos.mpr hg
    rw [fee_support] at h
    exact card_support_eq_two.mp (by omega)
  · intro hg
    rw [fee_support, card_support_eq_two.mpr hg, card_cycleType_eq_one.mpr hg.isCycle]

theorem sign_fee (g : G n) : sign g = (-1 : ℤˣ) ^ fee g := by
  rw [fee_cycle, sign_of_cycleType]

theorem sign_mod (g : G n) : sign g = (-1 : ℤˣ) ^ (fee g % 2) := by
  rw [sign_fee]
  conv_lhs => rw [← Nat.mod_add_div (fee g) 2]
  rw [pow_add,pow_mul,show (-1 : ℤˣ)^2 = 1 by decide, one_pow, mul_one]

theorem sign_pos_iff (g : G n) : sign g = 1 ↔ fee g % 2 = 0 := by
  rw [sign_mod]
  rcases (show fee g % 2 = 0 ∨ fee g % 2 = 1 by omega) with h | h <;> rw [h] <;> decide

theorem sign_neg_iff (g : G n) : sign g = -1 ↔ fee g % 2 = 1 := by
  rw [sign_mod]
  rcases (show fee g % 2 = 0 ∨ fee g % 2 = 1 by omega) with h | h <;> rw [h] <;> decide

end Reversals

namespace Reversals

namespace Least
variable {A B : Type}

def Optimal (c : A → ℕ) (x : A) := ∀ y, c x ≤ c y

noncomputable def count (c : A → ℕ) : ℕ :=
  Nat.card {x : A // Optimal c x}

theorem congr {c : A → ℕ} {d : B → ℕ} (f : A ≃ B) (h : ∀ x, c x = d (f x)) :
    count c = count d := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv f
  intro x
  constructor
  · intro hx y
    obtain ⟨z,rfl⟩ := f.surjective y
    simpa only [h] using hx z
  · intro hx y
    rw [h, h]
    exact hx (f y)

theorem count_at [Fintype A] {c : A → ℕ} {k : ℕ} (lower : ∀ x, k ≤ c x) (hit : ∃ x, c x = k) :
    count c = ∑ x, if c x = k then 1 else 0 := by
  obtain ⟨p,hp⟩ := hit
  have h : Optimal c = fun x => c x = k := by
    ext x
    exact ⟨fun hx => le_antisymm ((hx p).trans_eq hp) (lower x),
      fun he y => he.trans_le (lower y)⟩
  unfold count
  rw [h, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

end Least

namespace Named
open Equiv Equiv.Perm
variable {n : ℕ}

abbrev State (n : ℕ) := G n × G n
abbrev Config (n : ℕ) := State n × State n
abbrev Coords (n : ℕ) := G n × G n × G n × G n

def relative (X Y : State n) : G n := X.1⁻¹ * Y.2 * X.2⁻¹ * Y.1
def edge (X Y : State n) := fee (relative X Y)
def tau (Y : State n) := Y.2 * Y.1

@[simp] theorem start (Y : State n) : relative 1 Y = tau Y := by simp [relative,tau]

def cost (Y : State n) (p : Config n) := edge 1 p.1 + edge p.2 p.1 + edge p.2 Y
noncomputable def triples (Y : State n) := Least.count (cost Y)

def comm (g h : G n) : G n := g*h*g⁻¹*h⁻¹

/-- Y₀=(γ₀,t), X=(a,b), endpoint Y=(γ,δ).
The coordinates are δ b δ⁻¹, t δ⁻¹, τ₀, and the inverse of the middle edge. -/
def encode (Y : State n) (p : Config n) : Coords n :=
  (Y.2*p.2.2*Y.2⁻¹, p.1.2*Y.2⁻¹, tau p.1, (relative p.2 p.1)⁻¹)

def decode (Y : State n) (c : Coords n) : Config n :=
  let t := c.2.1 * Y.2
  let b := Y.2⁻¹ * c.1 * Y.2
  let γ := t⁻¹ * c.2.2.1
  ((γ,t),(t*b⁻¹*γ*c.2.2.2,b))

def param (Y : State n) : Config n ≃ Coords n where
  toFun := encode Y
  invFun := decode Y
  left_inv := by
    rintro ⟨⟨γ,t⟩,a,b⟩
    simp only [decode,encode,tau,relative,Prod.mk.injEq]
    repeat' first | constructor | group
  right_inv := by
    rintro ⟨g,h,u,v⟩
    simp only [encode,decode,tau,relative,Prod.mk.injEq]
    repeat' first | constructor | group

def lastEdge (z : G n) (c : Coords n) :=
  (comm c.1 c.2.1 * c.2.2.1 * c.2.2.2)⁻¹ * z

def costParam (z : G n) (c : Coords n) :=
  fee c.2.2.1 + fee c.2.2.2 + fee (lastEdge z c)

theorem last_encode (Y : State n) (p : Config n) :
    lastEdge (tau Y) (encode Y p) = relative p.2 Y := by
  simp only [lastEdge,comm,encode,tau,relative]
  group

theorem cost_param (Y : State n) (p : Config n) :
    cost Y p = costParam (tau Y) (param Y p) := by
  change cost Y p = costParam _ (encode Y p)
  rw [costParam,last_encode]
  simp [cost,edge,encode]

theorem triples_param (Y : State n) : triples Y = Least.count (costParam (tau Y)) :=
  Least.congr (param Y) (cost_param Y)

def conjugate (k : G n) : Coords n ≃ Coords n :=
  let f := (MulAut.conj k).toEquiv
  prodCongr f (prodCongr f (prodCongr f f))

theorem conjugate_cost (k z : G n) (c : Coords n) :
    costParam z c = costParam (k*z*k⁻¹) (conjugate k c) := by
  have h : lastEdge (k*z*k⁻¹) (conjugate k c) = k * lastEdge z c * k⁻¹ := by
    change lastEdge (MulAut.conj k z)
      (MulAut.conj k c.1, MulAut.conj k c.2.1,
        MulAut.conj k c.2.2.1, MulAut.conj k c.2.2.2) = MulAut.conj k (lastEdge z c)
    simp only [lastEdge,comm,map_mul,map_inv]
  rw [costParam,costParam,h,fee_conj]
  change _ = fee (k*c.2.2.1*k⁻¹) + fee (k*c.2.2.2*k⁻¹) + _
  rw [fee_conj,fee_conj]

theorem triples_shape {Y Z : State n} (h : shape (tau Y) = shape (tau Z)) :
    triples Y = triples Z := by
  obtain ⟨k,hk⟩ := isConj_iff.mp ((shape_eq_iff _ _).mp h)
  rw [triples_param,triples_param,← hk]
  exact Least.congr (conjugate k) (conjugate_cost k (tau Y))

end Named

open Named
variable {n : ℕ}

noncomputable def N3 (x : CycleType n) := triples (representative x,1)

theorem N3_named (Y : State n) : N3 (shape (tau Y)) = triples Y := by
  apply triples_shape
  simp [tau]

end Reversals

namespace Reversals.Reflections
open Equiv Equiv.Perm
variable {n : ℕ} {f g p q a b : G n}

structure Pair (f p q : G n) : Prop where
  prod : p*q = f
  l2 : p*p = 1
  r2 : q*q = 1
  left : p.support ≤ f.support
  right : q.support ≤ f.support

theorem split_sub {f p q : G n} (h : p*q = f) (hp : p.support ≤ f.support) :
    q.support ≤ f.support := by
  have he : q = p⁻¹*f := by rw [← h,inv_mul_cancel_left]
  rw [he]
  exact (support_mul_le _ _).trans (sup_le (by rwa [support_inv]) le_rfl)

theorem Pair.flip (h : Pair f p q) : Pair f q (q*p*q⁻¹) := by
  have hqi : q⁻¹ = q := inv_eq_of_mul_eq_one_right h.r2
  have he : q*(q*p*q⁻¹) = f := by rw [hqi,← mul_assoc,← mul_assoc,h.r2,one_mul,h.prod]
  refine ⟨he,h.r2,?_,h.right,split_sub he h.right⟩
  change (MulAut.conj q p)*(MulAut.conj q p) = 1
  rw [← map_mul,h.l2,map_one]

theorem involutions_mul (hp : p*p = 1) (hq : q*q = 1) (hd : p.Disjoint q) :
    (p*q)*(p*q) = 1 := by
  rw [mul_assoc, ← mul_assoc q, hd.commute.eq.symm, mul_assoc p q q, hq,mul_one,hp]

theorem Pair.join (hf : Pair f p q) (hg : Pair g a b) (hd : f.Disjoint g) :
    Pair (f*g) (p*a) (q*b) := by
  have he : p*a*(q*b) = f*g := by
    rw [mul_assoc, ← mul_assoc a, (hd.mono hf.right hg.left).commute.eq.symm,
      ← mul_assoc, ← mul_assoc, hf.prod, mul_assoc, hg.prod]
  have hl : (p*a).support ≤ (f*g).support := by
    rw [(hd.mono hf.left hg.left).support_mul,hd.support_mul]
    exact sup_le_sup hf.left hg.left
  exact ⟨he,involutions_mul hf.l2 hg.l2 (hd.mono hf.left hg.left),
    involutions_mul hf.r2 hg.r2 (hd.mono hf.right hg.right),hl,split_sub he hl⟩

def Balanced (p q : G n) : Prop :=
  q.support.card = p.support.card ∨ q.support.card = p.support.card + 2

theorem single (f : G n) (hf : f.IsCycle) (x : Fin n) (hx : f x ≠ x) :
    ∃ p q : G n, Pair f p q ∧ Balanced p q ∧ p x = x := by
  by_cases h2 : f (f x) = x
  · have he := hf.eq_swap_of_apply_apply_eq_self hx h2
    have hsq : f*f = 1 := by rw [he]; simp
    have hc : f.support.card = 2 := by rw [he,card_support_swap hx.symm]
    exact ⟨1,f,⟨one_mul _,one_mul _,hsq,by simp,le_rfl⟩,Or.inr (by simp [hc]),rfl⟩
  let s : G n := swap x (f x)
  let g := s*f
  have hs : s*s = 1 := by simp [s]
  have hg : g.support = f.support \ {x} := support_swap_mul_eq _ _ h2
  have hy : f x ∈ f.support := mem_support.mpr (f.injective.ne hx)
  have hy' : f x ∈ g.support := by rw [hg]; simp [hy,hx]
  obtain ⟨p,q,hpq,hb,hp⟩ := single g (hf.swap_mul hx h2) (f x) (mem_support.mp hy')
  have hsub : g.support ≤ f.support := by rw [hg]; exact Finset.sdiff_subset
  have hnot : x ∉ g.support := by rw [hg]; simp
  have hfix : q x = x := not_mem_support.mp fun hx' => hnot (hpq.right hx')
  have hpx : p x = x := not_mem_support.mp fun hx' => hnot (hpq.left hx')
  have hd : s.Disjoint p := by
    apply disjoint_iff_eq_or_eq.mpr
    intro z
    by_cases hz : z = x
    · exact Or.inr (hz.symm ▸ hpx)
    by_cases hz' : z = f x
    · exact Or.inr (hz'.symm ▸ hp)
    exact Or.inl (swap_apply_of_ne_of_ne hz hz')
  have he : (s*p)*q = f := by rw [mul_assoc,hpq.prod]; change s*(s*f)=f; rw [← mul_assoc,hs,one_mul]
  have hl : (s*p).support ≤ f.support := by
    rw [hd.support_mul]
    apply sup_le _ (hpq.left.trans hsub)
    change (swap x (f x)).support ≤ f.support
    rw [support_swap hx.symm]
    exact Finset.insert_subset (mem_support.mpr hx) (Finset.singleton_subset_iff.mpr hy)
  have hpq' : Pair f (s*p) q :=
    ⟨he,involutions_mul hs hpq.l2 hd,hpq.r2,hl,hpq.right.trans hsub⟩
  refine ⟨q, q*(s*p)*q⁻¹,hpq'.flip,?_,hfix⟩
  unfold Balanced at *
  have hc : s.support.card = 2 := card_support_swap hx.symm
  rw [card_support_conj,hd.card_support_mul,hc]
  omega
termination_by f.support.card
decreasing_by exact card_support_swap_mul hx

def HasPair (f : G n) := ∃ p q : G n, Pair f p q ∧ Balanced p q

theorem all (f : G n) : HasPair f := by
  induction f using cycle_induction_on with
  | base_one => exact ⟨1,1,⟨one_mul _,one_mul _,one_mul _,le_rfl,le_rfl⟩,Or.inl rfl⟩
  | base_cycles f hf =>
    obtain ⟨x,hx,_⟩ := hf
    obtain ⟨p,q,h,hb,_⟩ := single f ⟨x,hx,by assumption⟩ x hx
    exact ⟨p,q,h,hb⟩
  | induction_disjoint f g hd _ hf hg =>
    obtain ⟨p,q,hp,hbp⟩ := hf
    obtain ⟨a,b,ha,hba⟩ := hg
    by_cases he : q.support.card = p.support.card
    · refine ⟨p*a,q*b,hp.join ha hd,?_⟩
      unfold Balanced at *
      rw [(hd.mono hp.left ha.left).card_support_mul,
        (hd.mono hp.right ha.right).card_support_mul]
      omega
    · refine ⟨p*b,q*(b*a*b⁻¹),hp.join ha.flip hd,?_⟩
      unfold Balanced at *
      rw [(hd.mono hp.left ha.flip.left).card_support_mul,
        (hd.mono hp.right ha.flip.right).card_support_mul,card_support_conj]
      omega

end Reversals.Reflections

namespace Reversals
open Equiv Equiv.Perm
variable {n : ℕ} {f p q : G n}

namespace Reflections

theorem only_twos (h : p*p = 1) :
    p.cycleType = Multiset.replicate p.cycleType.card 2 := by
  apply Multiset.eq_replicate_card.mpr
  intro d hd
  have hpd := orderOf_dvd_of_pow_eq_one (show p^2 = 1 by rw [pow_two,h])
  exact le_antisymm (Nat.le_of_dvd (by decide : 0 < 2)
    ((dvd_of_mem_cycleType hd).trans hpd)) (two_le_of_mem_cycleType hd)

theorem twice_cycles (h : p*p = 1) : p.support.card = p.cycleType.card * 2 := by
  rw [← sum_cycleType]
  calc
    _ = (Multiset.replicate p.cycleType.card 2).sum := congrArg Multiset.sum (only_twos h)
    _ = _ := by simp

theorem balanced_conjugate (h : Pair f p q) (hb : Balanced p q) (hf : sign f = 1) :
    IsConj q p := by
  have he : sign p = sign q := by
    rw [← h.prod,sign_mul] at hf
    exact (inv_eq_of_mul_eq_one_left hf).symm.trans (by rw [← map_inv,sign_inv])
  have he' : fee p % 2 = 0 ↔ fee q % 2 = 0 := by rw [← sign_pos_iff, ← sign_pos_iff,he]
  rw [fee_support,fee_support] at he'
  have hp := twice_cycles h.l2
  have hq := twice_cycles h.r2
  unfold Balanced at hb
  have hc : q.cycleType.card = p.cycleType.card := by omega
  rw [isConj_iff_cycleType_eq]
  exact (only_twos h.r2).trans ((congrArg (fun j => Multiset.replicate j 2) hc).trans
    (only_twos h.l2).symm)

end Reflections

namespace Named

theorem comm_even (g h : G n) : sign (comm g h) = 1 := by
  simp only [comm,map_mul,map_inv]
  rw [mul_right_comm (sign g) (sign h) (sign g)⁻¹, mul_inv_cancel,one_mul,mul_inv_cancel]

theorem comm_iff (f : G n) : (∃ g h, comm g h = f) ↔ sign f = 1 := by
  constructor
  · rintro ⟨g,h,rfl⟩
    exact comm_even g h
  · intro hf
    obtain ⟨p,q,h,hb⟩ := Reflections.all f
    obtain ⟨g,hg⟩ := isConj_iff.mp (Reflections.balanced_conjugate h hb hf)
    exact ⟨g,q,by rw [comm,hg,inv_eq_of_mul_eq_one_right h.r2,h.prod]⟩

theorem odd_has_swap (hf : sign f = -1) : ∃ t : G n, t.IsSwap ∧ sign (f*t⁻¹) = 1 := by
  have hn : f ≠ 1 := by
    intro he
    rw [he,map_one] at hf
    revert hf; decide
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < f.support.card by
    have := two_le_card_support_of_ne_one hn
    omega)
  have hne := mem_support.mp hx
  refine ⟨swap (f x) x, ⟨_,_,hne,rfl⟩,?_⟩
  rw [sign_mul,sign_inv,hf,sign_swap hne]
  decide

theorem endpoint_product (f : G n) (c : Coords n) :
    comm c.1 c.2.1 * c.2.2.1 * c.2.2.2 * lastEdge f c = f :=
  mul_inv_cancel_left _ _

theorem cost_zero (z : G n) (c : Coords n) :
    costParam z c = 0 ↔ c.2.2.1 = 1 ∧ c.2.2.2 = 1 ∧ comm c.1 c.2.1 = z := by
  simp only [costParam,Nat.add_eq_zero_iff,fee_eq_zero]
  constructor
  · rintro ⟨⟨hu,hv⟩,hw⟩
    exact ⟨hu,hv,by simpa [hu,hv,hw] using endpoint_product z c⟩
  · rintro ⟨hu,hv,hc⟩
    exact ⟨⟨hu,hv⟩,by simp [lastEdge,hu,hv,hc]⟩

theorem cost_ge_odd (hf : sign f = -1) (c : Coords n) : 3 ≤ costParam f c := by
  have hn : costParam f c ≠ 0 := by
    intro h
    have he := (cost_zero f c).mp h
    have : sign f = 1 := (comm_iff f).mp ⟨_,_,he.2.2⟩
    rw [this] at hf
    revert hf; decide
  have ht (g : G n) : fee g = 0 ∨ 3 ≤ fee g := by
    by_cases h : g = 1
    · left; simp [h]
    · exact Or.inr (fee_ge_three h)
  have hu := ht c.2.2.1
  have hv := ht c.2.2.2
  have hw := ht (lastEdge f c)
  unfold costParam at *
  omega

theorem hit_even (hf : sign f = 1) : ∃ c, costParam f c = 0 := by
  obtain ⟨g,h,hg⟩ := (comm_iff f).mpr hf
  exact ⟨(g,h,1,1),(cost_zero _ _).mpr ⟨rfl,rfl,hg⟩⟩

theorem hit_odd (hf : sign f = -1) : ∃ c, costParam f c = 3 := by
  obtain ⟨t,ht,hf'⟩ := odd_has_swap hf
  obtain ⟨g,h,hg⟩ := (comm_iff _).mpr hf'
  refine ⟨(g,h,1,1),?_⟩
  have hw : lastEdge f (g,h,1,1) = t := by simp [lastEdge,hg]
  rw [costParam,hw,(fee_eq_three t).mpr ht]
  simp

end Named
end Reversals

namespace Reversals.Named
open Equiv Equiv.Perm Finset
variable {n : ℕ}

def F (z : G n) := ∑ p : State n, if comm p.1 p.2 = z then 1 else 0

def T (z : G n) : ℕ := if fee z = 3 then 1 else 0

theorem F_card (z : G n) :
    F z = Nat.card {p : State n // comm p.1 p.2 = z} := by
  rw [F, sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.cast_id]

theorem fee_gap (g : G n) : fee g = 0 ∨ 3 ≤ fee g := by
  by_cases h : g = 1
  · left; simp [h]
  · exact Or.inr (fee_ge_three h)

theorem first_three (u v w : G n) : fee u + fee v + fee w = 3 ↔
    (fee u = 3 ∧ v = 1 ∧ w = 1) ∨ (u = 1 ∧ fee v = 3 ∧ w = 1) ∨
    (u = 1 ∧ v = 1 ∧ fee w = 3) := by
  rw [← fee_eq_zero v,← fee_eq_zero w,← fee_eq_zero u]
  have := fee_gap u
  have := fee_gap v
  have := fee_gap w
  omega

theorem three_positions (t u v : G n) :
    (if fee u + fee v + fee ((u*v)⁻¹*t) = 3 then 1 else 0 : ℕ) =
      T t * ((if u = t ∧ v = 1 then 1 else 0) + (if u = 1 ∧ v = t then 1 else 0) +
        (if u = 1 ∧ v = 1 then 1 else 0)) := by
  by_cases hu : u = 1
  · subst u
    by_cases hv : v = 1
    · subst v
      by_cases ht : t = 1
      · subst t; simp [T]
      · simp [T, Ne.symm ht]
    · by_cases ht : v = t
      · subst v; simp [T,hv, Ne.symm hv]
      · simp only [first_three]; simp [hv,ht,inv_mul_eq_iff_eq_mul,Ne.symm ht]
  · by_cases hv : v = 1
    · subst v
      by_cases ht : u = t
      · subst u; simp [T,hu, Ne.symm hu]
      · simp only [first_three]; simp [hu,ht,inv_mul_eq_iff_eq_mul,Ne.symm ht]
    · simp [first_three,hu,hv]

theorem count_positions (t : G n) :
    (∑ u : G n, ∑ v : G n, if fee u + fee v + fee ((u*v)⁻¹*t) = 3 then 1 else 0) =
      3*T t := by
  simp_rw [three_positions]
  simp only [← mul_sum, sum_add_distrib, ite_and, sum_ite_irrel, sum_const_zero]
  simp
  ring

theorem comm_fiber (z : G n) :
    (∑ c : Coords n, if costParam z c = 0 then 1 else 0) = F z := by
  unfold F
  simp only [Fintype.sum_prod_type,cost_zero]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro h _
  by_cases he : comm g h = z <;> simp [he,ite_and]

theorem swap_fiber (z : G n) :
    (∑ c : Coords n, if costParam z c = 3 then 1 else 0) =
      3 * ∑ v : G n, F v * T (v⁻¹*z) := by
  have he : (∑ v : G n, F v*T (v⁻¹*z)) =
      ∑ p : State n, T ((comm p.1 p.2)⁻¹*z) := by
    unfold F
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp [ite_mul]
  rw [he]
  simp only [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro h _
  have hw (u v : G n) : lastEdge z (g,h,u,v) = (u*v)⁻¹*((comm g h)⁻¹*z) := by
    simp only [lastEdge]; group
  simp only [costParam,hw]
  exact count_positions _

theorem triples_even {Y : State n} (h : sign (tau Y) = 1) : triples Y = F (tau Y) := by
  rw [triples_param, Least.count_at (fun _ => Nat.zero_le _) (hit_even h),comm_fiber]

theorem triples_odd {Y : State n} (h : sign (tau Y) = -1) :
    triples Y = 3 * ∑ v : G n, F v * T (v⁻¹*tau Y) := by
  rw [triples_param,Least.count_at (cost_ge_odd h) (hit_odd h),swap_fiber]

theorem odd_correction (z : G n) :
    (∑ v : G n, F v * T (v⁻¹*z)) =
      ∑ t : G n, if fee t = 3 then F (z*t⁻¹) else 0 := by
  let e : G n ≃ G n :=
    { toFun := fun v => v⁻¹*z
      invFun := fun t => z*t⁻¹
      left_inv := by intro v; dsimp; group
      right_inv := by intro t; dsimp; group }
  rw [← e.sum_comp (fun t => if fee t = 3 then F (z*t⁻¹) else 0)]
  apply sum_congr rfl
  intro v _
  change _ = if fee (v⁻¹*z) = 3 then F (z*(v⁻¹*z)⁻¹) else 0
  rw [show z*(v⁻¹*z)⁻¹ = v by group]
  simp [T,mul_ite]

theorem F_vanish {z : G n} (h : sign z = -1) : F z = 0 := by
  apply sum_eq_zero
  intro p _
  have hn : comm p.1 p.2 ≠ z := by
    intro he
    rw [← he,comm_even] at h
    revert h; decide
  exact if_neg hn

theorem correction_vanish {z : G n} (h : sign z = 1) :
    (∑ v : G n, F v * T (v⁻¹*z)) = 0 := by
  rw [odd_correction]
  apply sum_eq_zero
  intro t _
  split_ifs with ht
  · apply F_vanish
    rw [sign_mul,sign_inv,h,one_mul,sign_fee,ht]
    decide
  · rfl

theorem triples_formula (Y : State n) :
    triples Y = F (tau Y) + 3 * ∑ v : G n, F v * T (v⁻¹*tau Y) := by
  by_cases h : fee (tau Y) % 2 = 0
  · have hp := (sign_pos_iff _).mpr h
    rw [triples_even hp,correction_vanish hp,mul_zero,add_zero]
  · have hm := (sign_neg_iff (tau Y)).mpr (by omega)
    rw [triples_odd hm,F_vanish hm,zero_add]

theorem N3_comm (z : G n) :
    N3 (shape z) = F z + 3 * ∑ v : G n, F v * T (v⁻¹*z) := by
  have h := (N3_named (z,1)).trans (triples_formula (z,1))
  simpa [tau] using h

end Reversals.Named

namespace Reversals.Marked
open Equiv Equiv.Perm Finset
variable {n : ℕ}

def arrangements (a : Multiset ℕ) : ℕ := ∏ j ∈ a.toFinset, (a.count j).factorial
def z (a : Multiset ℕ) := a.prod * arrangements a

theorem arr_extend {a : Multiset ℕ} {s : Finset ℕ} (h : a.toFinset ⊆ s) :
    arrangements a = ∏ j ∈ s, (a.count j).factorial := by
  apply prod_subset h
  intro j _ hj
  simp [Multiset.count_eq_zero.mpr (fun he => hj (Multiset.mem_toFinset.mpr he))]

theorem z_ones (a : Multiset ℕ) (h : 1 ∉ a) (k : ℕ) :
    z (a + Multiset.replicate k 1) = k.factorial * z a := by
  have hm : (a + Multiset.replicate k 1).toFinset ⊆ insert 1 a.toFinset := by
    intro j hj
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hj) with h|h
    · exact mem_insert_of_mem (Multiset.mem_toFinset.mpr h)
    rw [Multiset.eq_of_mem_replicate h]
    exact mem_insert_self _ _
  have hu : 1 ∉ a.toFinset := by simpa using h
  rw [z,arr_extend hm,prod_insert hu,Multiset.prod_add,Multiset.prod_replicate,one_pow,
    mul_one,Multiset.count_add,Multiset.count_replicate_self,Multiset.count_eq_zero.mpr h,
    zero_add,mul_left_comm,z]
  congr 2
  apply prod_congr rfl
  intro j hj
  have he : j ≠ 1 := by rintro rfl; exact hu hj
  simp [Multiset.count_add,Multiset.count_replicate,he,Ne.symm he]

theorem central_card (g : G n) :
    Nat.card (Subgroup.centralizer {g}) = z (shape g).parts := by
  have h : 1 ∉ g.cycleType := fun ht => (lt_irrefl 1) (one_lt_of_mem_cycleType ht)
  change _ = z g.partition.parts
  rw [parts_partition,z_ones g.cycleType h,nat_card_centralizer,sum_cycleType]
  simp only [z,arrangements,mul_assoc]

end Reversals.Marked

namespace Reversals.Marked
open Equiv Equiv.Perm Finset Named
variable {n : ℕ}

theorem eq_move (a b v : G n) :
    comm a b = v ↔ a*b = (v*b)*a := by
  rw [Named.comm,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]

theorem conjugators (v b : G n) :
    (∑ a : G n, if comm a b = v then 1 else 0 : ℕ) =
      if shape b = shape (v*b) then z (shape b).parts else 0 := by
  split
  · rename_i h
    obtain ⟨c,hc⟩ := isConj_iff.mp ((shape_eq_iff b (v*b)).mp h)
    have hmove : (v*b)*c = c*b := by
      rw [← hc]; group
    have he (a : G n) :
        a ∈ Subgroup.centralizer {b} ↔ comm (c*a) b = v := by
      rw [Subgroup.mem_centralizer_singleton_iff,eq_move,← mul_assoc (v*b),hmove,
        mul_assoc,mul_assoc,mul_right_inj]
    let e : ↥(Subgroup.centralizer {b}) ≃ {a : G n // comm a b = v} :=
      Equiv.subtypeEquiv (Equiv.mulLeft c) he
    rw [← central_card,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,
      sum_boole,Nat.cast_id]
  rename_i h
  apply sum_eq_zero
  intro a _
  rw [if_neg]
  intro ha
  apply h
  have ht := (eq_move _ _ _).mp ha
  exact (shape_eq_iff _ _).mpr (isConj_iff.mpr ⟨a,mul_inv_eq_iff_eq_mul.mpr ht⟩)

theorem comm_sum (v : G n) :
    F v = ∑ b : G n, if shape b = shape (v*b) then z (shape b).parts else 0 := by
  rw [F,Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun b _ => conjugators v b

theorem total_F (n : ℕ) : ∑ g : G n, F g = n.factorial ^ 2 := by
  unfold F
  rw [sum_comm]
  simp [State,Fintype.card_perm,sq]

end Reversals.Marked
