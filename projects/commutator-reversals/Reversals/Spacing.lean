import Reversals.Signed

/-! # The same target at several spacings

All finite assertions are separate from the analytic estimates locating
the minimizing type and excluding endpoint ties on most degrees. -/

set_option autoImplicit false
namespace Reversals
namespace Scan

def optimizer (n s t : ℕ) : Triple :=
  if n = 3*(t+s) then ⟨t,t+s,t+2*s⟩ else ⟨t,t+evenCeil s,n-2*t-evenCeil s⟩

def Spaced (F : Triple → ℕ) (n s : ℕ) (τ : Triple) (q : ℕ) :=
  Admissible n s 2 τ ∧ τ.j < q ∧ q+2 ≤ last n s ∧ Lower F n s τ q

variable {n s q t : ℕ} {τ : Triple}

theorem optimizer_valid (hn : n%2 = 1) (ht : t%2 = 0)
    (hl : 2 ≤ t) (hu : t ≤ last n s) : Admissible n s t (optimizer n s t) := by
  unfold last at hu
  have hlo : 3*(t+s) ≤ n := by omega
  rw [optimizer]
  split
  · simp only [Admissible]; omega
  · rename_i hne
    have hg : 3*t+2*evenCeil s+s ≤ n := by
      by_cases h : s%2 = 0
      · rw [evenCeil,h]; omega
      · have hs : s%2 = 1 := by omega
        have hn' : n ≠ 3*(t+s)+1 := by omega
        rw [evenCeil,hs]
        omega
    simp only [Admissible,evenCeil] at *
    omega

theorem forced_end (hn : n = 3*(q+s)) (ht : Admissible n s q τ) :
    τ = optimizer n s q := by
  unfold Admissible at ht
  rw [optimizer,if_pos hn]
  cases τ
  simp only [Triple.mk.injEq] at *
  omega

theorem terminal_parity (hn : n%2 = 1) (ht : t%2 = 0) (he : n = 3*(t+s)) :
    s%2 = 1 ∧ n%6 = 3 := by omega

theorem entry_and_exit {F : Triple → ℕ} (h : Spaced F n s τ q) :
    τ.i + s ≤ τ.j ∧ τ.j + s ≤ τ.l ∧
    (∃ v, Admissible n 0 (τ.j+1) v ∧ F v < F τ) ∧
    (∃ w, Admissible n 0 (τ.j+1) w ∧ F τ < F w) := by
  rcases h with ⟨ht,hj,hq,⟨v,hv,hl⟩,hh⟩
  obtain ⟨w,hw⟩ := (feasible (q:=q+1) (s:=s) (n:=n) (by omega)).mpr (by omega)
  refine ⟨ht.2.2.1,ht.2.2.2.1,⟨v,?_,hl⟩,⟨w,?_,hh w hw⟩⟩ <;>
    unfold Admissible at * <;> omega

theorem spaced_bracket {F : Triple → ℕ} (hj : τ.j%2 = 1) (hj' : τ.j < q)
    (ht : Admissible n s 2 τ) (hq : q+2 ≤ last n s)
    (hmin : ∀ a, τ.j < a → evenCeil a ≤ last n s →
      Minimizes F n s a (optimizer n s (evenCeil a))) :
    Spaced F n s τ q ↔ (∃ k, q = τ.j+1+2*k) ∧
       F (optimizer n s q) < F τ ∧ F τ < F (optimizer n s (q+2)) := by
  have he := lower_iff (t:=τ) (hmin q hj' (by unfold evenCeil; omega))
    (hmin (q+1) (by omega) (by unfold evenCeil; omega))
  by_cases h : q%2 = 0
  · rw [show evenCeil q = q by unfold evenCeil; omega,
        show evenCeil (q+1) = q+2 by unfold evenCeil; omega] at he
    exact ⟨fun h' => ⟨⟨(q-τ.j-1)/2,by omega⟩,he.mp h'.2.2.2⟩,
      fun h' => ⟨ht,hj',hq,he.mpr h'.2⟩⟩
  · rw [show evenCeil q = evenCeil (q+1) by unfold evenCeil; omega] at he
    constructor
    · intro h'
      have hb := he.mp h'.2.2.2
      exact (Nat.lt_asymm hb.1 hb.2).elim
    · rintro ⟨⟨k,hk⟩,_⟩
      omega

end Scan

namespace Spacing
open Signed
variable {A : ℕ → ℕ → ℝ} {T : ℝ} {s r k d j : ℕ}

def Bracket (a : ℕ → ℝ) (T : ℝ) (k : ℕ) := a k < T ∧ T < a (k+1)

def Present (A : ℕ → ℕ → ℝ) (T : ℝ) (s : ℕ) := ∃ k, Bracket (A s) T k

/-- Only the original crossing and the brackets up to its upper endpoint
are needed. Extending a finite list constantly at its last value is allowed. -/
structure Path (A : ℕ → ℕ → ℝ) (T : ℝ) (d k : ℕ) : Prop where
  start : Bracket (A 0) T k
  ordered : ∀ s ≤ d, Monotone (A s)
  nested : ∀ s r, s ≤ r → r ≤ d → ∀ j ≤ k+1, A s j ≤ A r j
  between : ∀ s ≤ d, ∀ j ≤ k, A s j < A 0 (j+1)
  noTie : ∀ s ≤ d, A s k ≠ T
  paired : ∀ r, 2*r+2 ≤ d → A (2*r+1) 0 = A (2*r+2) 0

theorem decreasing (p : Path A T d k) (hs : s ≤ r) (hr : r ≤ d)
    {i j : ℕ} (hi : Bracket (A s) T i) (hj : Bracket (A r) T j) (hik : i ≤ k) :
    j ≤ i := by
  by_contra! h
  have hu := p.nested s r hs hr (i+1) (by omega)
  exact (not_lt.mpr ((p.ordered r hr h).trans_lt hj.1).le) (hi.2.trans_le hu)

theorem location (p : Path A T d k) (hs : s ≤ d) (hj : Bracket (A s) T j) :
    j ≤ k ∧ k ≤ j+1 := by
  refine ⟨decreasing p (Nat.zero_le _) hs p.start hj le_rfl,?_⟩
  by_contra! h
  have he := p.between s hs (j+1) (by omega)
  have hl := p.ordered 0 (Nat.zero_le _) (show j+1+1 ≤ k by omega)
  exact (lt_irrefl T) (hj.2.trans (he.trans_le hl) |>.trans p.start.1)

theorem entry (p : Path A T d k) (hs : s ≤ d) : Present A T s ↔ A s 0 < T := by
  constructor
  · rintro ⟨i,hi⟩
    exact (p.ordered s hs (Nat.zero_le _)).trans_lt hi.1
  · intro h
    rcases lt_or_gt_of_ne (p.noTie s hs) with hlt|hgt
    · exact ⟨k,hlt,p.start.2.trans_le (p.nested 0 s (Nat.zero_le _) hs _ le_rfl)⟩
    · have hk : 0 < k := by
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn] at hgt
        linarith
      refine ⟨k-1,?_⟩
      have hi := p.between s hs (k-1) (by omega)
      rw [Nat.sub_add_cancel hk] at hi
      exact ⟨hi.trans p.start.1,by rwa [Nat.sub_add_cancel hk]⟩

theorem persists (p : Path A T d k) (hk : 1 ≤ k) (hs : s ≤ d) : Present A T s :=
  (entry p hs).mpr ((p.between s hs 0 (Nat.zero_le _)).trans
    ((p.ordered 0 (Nat.zero_le _) hk).trans_lt p.start.1))

theorem nested_presence (p : Path A T d k) (hs : s ≤ r) (hr : r ≤ d)
    (hp : Present A T r) : Present A T s :=
  (entry p (hs.trans hr)).mpr ((p.nested s r hs hr 0 (Nat.zero_le _)).trans_lt
    ((entry p hr).mp hp))

theorem loss (p : Path A T d k) (hs : s < d)
    (hin : Present A T s) (hout : ¬ Present A T (s+1)) :
    k = 0 ∧ s%2 = 0 ∧ A s 0 < T ∧ T < A (s+1) 0 := by
  have hk : k = 0 := by
    by_contra hn
    exact hout (persists p (by omega) hs)
  have hl := (entry p hs.le).mp hin
  have hn := mt (entry p hs).mpr hout
  have ht : T < A (s+1) 0 := by
    have he := p.noTie (s+1) hs
    rw [hk] at he
    exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm he)
  refine ⟨hk,?_,hl,ht⟩
  by_contra h
  have he := p.paired (s/2) (by omega)
  rw [show 2*(s/2)+1=s by omega,show 2*(s/2)+2=s+1 by omega] at he
  linarith

noncomputable def threshold (ρ : ℝ) (s : ℕ) := (1+ρ^((s+1)/2))/2

theorem all_spacing {ρ x : ℝ} (hp : 0 < ρ) (hx : x < 1/2) (s : ℕ) :
    x < threshold ρ s := by
  have := pow_pos hp ((s+1)/2)
  unfold threshold
  linarith

theorem stop_iff {ρ x : ℝ} (a : ℕ) :
    threshold ρ (2*a+1) < x ∧ x < threshold ρ (2*a) ↔ Shell ρ a (2*x-1) := by
  rw [threshold,threshold,Shell,show (2*a+1+1)/2=a+1 by omega,
      show (2*a+1)/2=a by omega]
  constructor <;> intro <;> constructor <;> linarith

theorem stop_position {ρ : ℝ} (hp : 0 < ρ) (a : ℕ) (x : ℝ) :
    frac (threshold ρ (2*a)) x (threshold ρ (2*a+1)) = decode ρ a (2*x-1) := by
  rw [← fraction_decode hp,threshold,threshold,show (2*a+1+1)/2=a+1 by omega,
    show (2*a+1)/2=a by omega,frac,frac]
  rw [show (1+ρ^a)/2-x = (ρ^a-(2*x-1))/2 by ring,
      show (1+ρ^a)/2-(1+ρ^(a+1))/2 = (ρ^a-ρ^(a+1))/2 by ring,
      div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem first_step {ρ u : ℝ} (hp : 0 < ρ) (hl : ρ < 1) (k : ℕ) :
    threshold ρ 1 * ρ^k < encode ρ k u ↔ u < 1/2 := by
  unfold threshold encode
  rw [mul_comm _ (ρ^k),mul_lt_mul_left (pow_pos hp _)]
  norm_num
  constructor <;> intro h
  · by_contra! hg
    nlinarith
  · nlinarith

theorem half_limit {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) :
    Filter.Tendsto (threshold ρ) Filter.atTop (nhds (1/2)) := by
  have hh : Filter.Tendsto (fun s : ℕ => (s+1)/2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 (fun n => Filter.eventually_atTop.2 ⟨2*n,fun m hm => by omega⟩)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hl).comp hh
  simpa only [Function.comp_def,zero_add,add_zero,threshold] using
    ((ht.const_add (1:ℝ)).div_const 2)

end Spacing
end Reversals
