import Reversals.OrdinaryLaw

/-! # From estimates on (m/2,m] to all cutoffs

The only asymptotic inputs here are unweighted by phase. The first
concerns a centred binomial moment, separately on each residue. The
second concerns a fixed boundary tail. The exponent in the error bound
may depend on the fixed order. No error rate is required.
-/

noncomputable section
namespace Reversals.Grid
open Finset Experiment Filter Topology Poisson
open scoped Classical

def SmallBlocks (D : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, |D m - D (m/2)| ≤ ε*m

variable {D : ℕ → ℝ} {X P U : ℕ → ℕ} {B a y z : ℝ}

theorem bound (hd : SmallBlocks D) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ m : ℕ, |D m| ≤ C + 2*ε*m := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hd ε he)
  refine ⟨∑ i ∈ range (K+1), |D i|,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ K
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact single_le_sum (f:=fun i => |D i|) (fun i _ => abs_nonneg _) (mem_range.mpr (by omega))
    have hi := ih (m/2) (by omega)
    have ht : 2*((m/2:ℕ):ℝ) ≤ m := by exact_mod_cast (show 2*(m/2) ≤ m by omega)
    have hh := mul_le_mul_of_nonneg_left ht he.le
    have htri := abs_add_le (D m - D (m/2)) (D (m/2))
    rw [sub_add_cancel] at htri
    linarith [hK m (by omega)]

/-- Uniform in moving prefixes U, even when they stay bounded. -/
theorem small_prefix (hd : SmallBlocks D) (hx : Tendsto X atTop atTop)
    (hu : ∀ N, U N ≤ X N) :
    Tendsto (fun N => D (U N)*atom (X N)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,hC⟩ := bound hd (show 0 < ε/8 by positivity)
  have hv : Tendsto (fun N => C*atom (X N)) atTop (𝓝 0) := by
    have hh := Crossings.negligible hx 1
    simp only [Nat.cast_one,one_mul] at hh
    simpa only [mul_zero] using hh.const_mul C
  filter_upwards [(tendsto_order.mp hv).2 (ε/2) (by positivity),tendsto_atTop.mp hx 1]
    with N hN hp
  have ha := atom_nonneg (X N)
  have hb : (U N:ℝ)*atom (X N) ≤ 2 := by
    rw [atom,odd_card,mul_one_div,div_le_iff₀ (by exact_mod_cast
      (show 0 < (X N+1)/2 by omega) : (0:ℝ) < ((X N+1)/2:ℕ))]
    have hU := hu N
    exact_mod_cast (show U N ≤ 2*((X N+1)/2) by omega)
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ha]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hC (U N)) ha) (by
    linarith [mul_le_mul_of_nonneg_left hb he.le])

def discrepancy (v : ℕ → ℝ) (c : ℝ) (r m : ℕ) :=
  ∑ n ∈ odds m, if n%6 = r then v n - c else 0

def centred (B a : ℝ) (k : ℕ) := discrepancy (fun n => basis k (bulk B n)) (term a k)

def errors (B : ℝ) (j m : ℕ) :=
  ∑ n ∈ odds m, if Mistake B j n then (1:ℝ) else 0

structure Blocks (B a : ℝ) : Prop where
  moments : ∀ k, 1 ≤ k → ∀ r, Residue r → SmallBlocks (centred B a k r)
  exceptional : ∀ j, 1 ≤ j → SmallBlocks (errors B j)

theorem difference (h : Track X P y) (hz : 0 ≤ z) (r N : ℕ) (v : ℕ → ℝ) (c : ℝ) :
    cdf (X N) (P N) r (fun n => atom (X N)*v n) z -
     c * cdf (X N) (P N) r (fun _ => atom (X N)) z =
    discrepancy v c r (last (X N) (P N) z) * atom (X N) := by
  have hf : ((odds (X N)).filter fun n => n%6=r ∧ (n:ℝ)/P N ≤ z) =
      (odds (last (X N) (P N) z)).filter fun n => n%6=r := by
    ext n
    simp only [odds,mem_filter,mem_range,Nat.lt_succ_iff,last,le_min_iff,
      div_le_iff₀ (by exact_mod_cast h.pos N : (0:ℝ) < P N),
      ← Nat.le_floor_iff (show 0 ≤ z*P N by positivity)]
    tauto
  simp only [cdf,discrepancy,← sum_filter,hf,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  ring

theorem prefixes (h : Track X P y) {v : ℕ → ℝ} {c : ℝ}
    (hd : ∀ r, Residue r → SmallBlocks (discrepancy v c r)) :
    LocalLaw X P (fun N n => atom (X N) * v n) y c := by
  intro r hr z hz
  have hm := small_prefix (hd r hr) h.grows
    (U:=fun N => last (X N) (P N) z) (fun N => min_le_left _ _)
  have hh := hm.add ((uniform h hr hz).const_mul c)
  rw [zero_add] at hh
  apply hh.congr'
  exact Eventually.of_forall fun N => (sub_eq_iff_eq_add.mp (difference h hz r N v c)).symm

theorem rare (hx : Tendsto X atTop atTop)
    (he : ∀ j, 1 ≤ j → SmallBlocks (errors B j)) : Rare X B := by
  intro j
  cases j with
  | zero =>
    simp [select,Mistake,Ideal]
  | succ j =>
    apply (small_prefix (he (j+1) (Nat.succ_pos _)) hx
      (U:=X) (fun N => le_rfl)).congr'
    exact Eventually.of_forall fun N => by
      simp only [errors,select,sum_mul,ite_mul,one_mul,zero_mul]

theorem estimates (hb : Blocks B a) : Estimates B a := by
  intro X P y h
  exact ⟨fun k hk => prefixes h (hb.moments k hk), rare h.grows hb.exceptional⟩

theorem law (hb : Blocks B Intensity.total) (h : Track X P y) :
    Tendsto (fun N => ∑' t, |histogram (X N) t - limitMass y Intensity.total t|)
      atTop (𝓝 0) := by
  obtain ⟨hm,he⟩ := estimates hb X P y h
  exact limit h hm he

theorem ordinary_law (hb : Blocks B Intensity.total) (hc : Crossings.EventuallyValid)
    (h : Track X P y) :
    Tendsto (fun N => ∑' t, |Crossings.hist (X N) t - limitMass y Intensity.total t|)
      atTop (𝓝 0) := by
  obtain ⟨hm,he⟩ := estimates hb X P y h
  exact Crossings.limit hc h hm he

end Reversals.Grid
end
