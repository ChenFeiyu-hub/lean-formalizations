import Reversals.Exceptional

/-! # Which frequencies occur?

Every sequence of cutoffs tending to infinity has a subtrack, and each
phase in the interval from 1 to 16/15 is attained by explicit cutoffs.
These facts give the full interval of subsequential frequencies. The
arithmetic statement is unconditional. The statement for commutator
counts uses local bulk moments and a zero-density exceptional set.
-/

noncomputable section
namespace Reversals.Grid
open Filter Topology Experiment Phase Set

def ray (m : ℕ) := 2^(2*m+1)

theorem ray_pos (m : ℕ) : 0 < ray m := Nat.two_pow_pos _

theorem ray_eq (m : ℕ) : ray m = 2*4^m := by
  rw [ray,pow_succ,pow_mul]
  rw [show (2:ℕ)^2 = 4 by decide,mul_comm]

theorem dyadic_track : Track ray ray 1 where
  dyadic m := ⟨m,rfl⟩
  lower _ := le_rfl
  upper m := by have := ray_pos m; omega
  growing := (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
    (tendsto_atTop_mono (f:=id) (g:=fun n : ℕ => 2*n+1) (fun n => by simp; omega) tendsto_id)
  phase := by
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    exact Eventually.of_forall fun m => (div_self (by exact_mod_cast (ray_pos m).ne' :
      (ray m:ℝ) ≠ 0)).symm

def atPhase (y : ℝ) (m : ℕ) := ⌊y*ray m⌋₊

theorem realize {y : ℝ} (hy : 1 ≤ y) (hy' : y < 4) : Track (atPhase y) ray y where
  dyadic := dyadic_track.dyadic
  lower m := by
    have hp := Nat.cast_nonneg (α:=ℝ) (ray m)
    exact (Nat.le_floor_iff (by nlinarith : 0 ≤ y*ray m)).mpr (by nlinarith)
  upper m := by
    have hp : (0:ℝ) < ray m := by exact_mod_cast ray_pos m
    apply (Nat.floor_lt (by nlinarith : 0 ≤ y*ray m)).mpr
    push_cast
    nlinarith
  growing := dyadic_track.growing
  phase := by
    have hg : Tendsto (fun m => y*(ray m:ℝ)/ray m) atTop (𝓝 y) := by
      apply (tendsto_const_nhds (x:=y)).congr'
      exact Eventually.of_forall fun m => (mul_div_cancel_right₀ y
        (by exact_mod_cast (ray_pos m).ne' : (ray m:ℝ) ≠ 0)).symm
    apply scale_limit (C:=1) dyadic_track hg
    intro m
    have hp := Nat.cast_nonneg (α:=ℝ) (ray m)
    rw [atPhase,abs_sub_le_iff]
    constructor <;> linarith [Nat.floor_le (show 0 ≤ y*ray m by nlinarith),
        Nat.lt_floor_add_one (y*ray m)]

def current (x : ℕ) := ray (Nat.log 4 (x/2))

theorem current_bounds {x : ℕ} (hx : 2 ≤ x) : current x ≤ x ∧ x < 4*current x := by
  have hl := Nat.pow_log_le_self 4 (show x/2 ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < (4:ℕ)) (x/2)
  rw [pow_succ] at hu
  rw [current,ray_eq]
  omega

theorem extract {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∃ P y, Track (X ∘ φ) P y := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 (tendsto_atTop.mp hx 2)
  let Z := fun n => X (n+d)
  let Q := fun n => current (Z n)
  have hz (n : ℕ) : Q n ≤ Z n ∧ Z n < 4*Q n := current_bounds (hd _ (by omega))
  have hp (n : ℕ) : 0 < Q n := ray_pos _
  have hi : Tendsto (fun n : ℕ => n+d) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n d) tendsto_id
  have hq : Tendsto Q atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [tendsto_atTop.mp (hx.comp hi) (4*b)] with n hn
    change 4*b ≤ Z n at hn
    have := (hz n).2
    omega
  have hi' (n : ℕ) : (Z n:ℝ)/Q n ∈ Icc (1:ℝ) 4 := by
    have hq' : (0:ℝ) < Q n := by exact_mod_cast hp n
    exact ⟨(one_le_div hq').mpr (by exact_mod_cast (hz n).1),
      (div_le_iff₀ hq').mpr (by exact_mod_cast (hz n).2.le)⟩
  obtain ⟨y,_,ψ,hψ,hy⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun n => (Z n:ℝ)/Q n) hi'
  exact ⟨fun n => ψ n+d,hi.comp hψ.tendsto_atTop,Q ∘ ψ,y,
    fun n => ⟨Nat.log 4 (Z (ψ n)/2),rfl⟩,fun n => (hz _).1,fun n => (hz _).2,
    hq.comp hψ.tendsto_atTop,hy⟩

def Accumulates (f : ℕ → ℝ) (z : ℝ) : Prop :=
  ∃ X : ℕ → ℕ, Tendsto X atTop atTop ∧ Tendsto (f ∘ X) atTop (𝓝 z)

theorem interval (f : ℕ → ℝ) (g : ℝ → ℝ)
    (h : ∀ X P y, Track X P y → Tendsto (f ∘ X) atTop (𝓝 (g y)))
    (hb : ∀ y, 1 ≤ y → y ≤ 4 → g 1 ≤ g y ∧ g y ≤ g (16/15))
    (hc : ContinuousOn g (Icc 1 (16/15))) (z : ℝ) :
    Accumulates f z ↔ g 1 ≤ z ∧ z ≤ g (16/15) := by
  constructor
  · rintro ⟨X,hx,hz⟩
    obtain ⟨φ,hφ,P,y,ht⟩ := extract hx
    have he : z = g y := tendsto_nhds_unique (hz.comp hφ) (h _ _ _ ht)
    rw [he]
    exact hb y ht.bounds.1 ht.bounds.2
  · intro hz
    obtain ⟨y,hy,rfl⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 16/15) hc hz
    have ht := realize hy.1 (by linarith [hy.2])
    exact ⟨_,ht.grows,h _ _ _ ht⟩

theorem continuous_first : ContinuousOn first (Icc 1 (16/15)) := by
  have ht (c : ℝ) : ContinuousOn (fun y => tail y c) (Icc 1 (16/15)) := by
    apply ContinuousOn.div _ continuousOn_id
    · intro y hy
      change y ≠ 0
      linarith [hy.1]
    · exact (((continuous_id.sub continuous_const).min continuous_const).add
        continuous_const).continuousOn
  exact ((((ht (1/15)).add (ht (1/63))).add (ht (1/255))).div_const 3)

def idealFrequency (x : ℕ) := select x (fun _ => atom x) (Ideal 1)

theorem arithmetic_interval (z : ℝ) :
    Accumulates idealFrequency z ↔ 463/48195 ≤ z ∧ z ≤ 463/12852 := by
  have hf {y : ℝ} (hy : 1 ≤ y) : mixedTail y 1 = first y := by
    have he := mixed_zero hy
    rw [weight,show mixedTail y 0 = 1 by simp [mixedTail],Nat.zero_add] at he
    linarith
  have hs : Accumulates idealFrequency z ↔ first 1 ≤ z ∧ z ≤ first (16/15) := by
    apply interval _ _ _ _ continuous_first
    · intro X P y ht
      rw [← hf ht.bounds.1]
      exact arithmetic ht 1
    intro y hy hy'
    rw [first_exact.1,first_exact.2.1]
    exact first_extrema hy hy'
  simpa only [first_exact.1,first_exact.2.1] using hs

def Estimates (B a : ℝ) : Prop :=
  ∀ X P y, Track X P y → BulkMoments X P B y a ∧ Rare X B

theorem incidence_interval {B a : ℝ} (h : Estimates B a) (z : ℝ) :
    Accumulates frequency z ↔ incidence 1 a ≤ z ∧ z ≤ incidence (16/15) a := by
  have hc : ContinuousOn (fun y => incidence y a) (Icc 1 (16/15)) := by
    apply (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub
      continuous_first)) : ContinuousOn (fun y => 1 - Real.exp (-a)*(1-first y))
        (Icc 1 (16/15))).congr
    exact fun _ hy => incidence_eq hy.1 a
  apply interval _ _ _ _ hc
  · intro X P y ht
    obtain ⟨hm,he⟩ := h _ _ _ ht
    exact incidence_limit ht.grows (derive ht hm he)
  intro y hy hy'
  exact ⟨(extremes hy hy' a).1,(extremes hy hy' a).2.1⟩

theorem no_limit {B a : ℝ} (h : Estimates B a) :
    ¬ ∃ p, Tendsto frequency atTop (𝓝 p) := by
  have ht := realize (by norm_num : (1:ℝ) ≤ 16/15) (by norm_num)
  obtain ⟨hm,he⟩ := h _ _ _ dyadic_track
  obtain ⟨hm',he'⟩ := h _ _ _ ht
  exact oscillation dyadic_track.grows ht.grows (derive dyadic_track hm he) (derive ht hm' he')

end Reversals.Grid
end
