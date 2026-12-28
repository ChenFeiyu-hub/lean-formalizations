import Reversals.Budget

/-! # Combining traces and a numerical report

This is the finite criterion (7.6). A report can be any real number in a
closed interval and is assessed in the worst case, including its ends.
The comparison scores along each list are assumed nondecreasing. -/

noncomputable section
namespace Reversals.Cutoff
open Scan
open scoped Classical
set_option maxHeartbeats 1200000

variable {n : ℕ} {b : ℤ} {ε : ℝ}

def value (n t : ℕ) : ℝ := (score n (repeated n t) : ℝ) / (2 * (n.factorial : ℝ))

def Ordered (n : ℕ) := ∀ i d k l, Valid n i d l → k ≤ l →
  value n (length i d k) ≤ value n (length i d l)

def Reliable (n : ℕ) (b : ℤ) (ε : ℝ) : Prop :=
  ∃ rule : ℕ → ℕ → ({x : CycleType n // ((Alt.natural n).dim x : ℤ) ≤ b} → ℝ) →
      ℝ → Bool × Bool, ∀ i d k, Valid n i d k →
    ∀ r : ℝ, |r - value n (length i d k)| ≤ ε →
      rule i d (traceView n b (length i d k)) r = answer n i d k

def Conflict (n : ℕ) (b : ℤ) (ε : ℝ) (i d k l : ℕ) (r : ℝ) : Prop :=
  Valid n i d k ∧ Valid n i d l ∧
  traceView n b (length i d k) = traceView n b (length i d l) ∧
  |r - value n (length i d k)| ≤ ε ∧ |r - value n (length i d l)| ≤ ε ∧
  answer n i d k ≠ answer n i d l

theorem ambiguous : ¬ Reliable n b ε ↔ ∃ i d k l r, k < l ∧ Conflict n b ε i d k l r := by
  constructor
  · intro h
    by_contra hn
    apply h
    let P := fun (i d : ℕ) x (r : ℝ) (k : ℕ) =>
      Valid n i d k ∧ traceView n b (length i d k) = x ∧ |r-value n (length i d k)| ≤ ε
    refine ⟨fun i d x r => if he : ∃ j, P i d x r j then answer n i d he.choose
                             else (false,false),?_⟩
    intro i d k hk r hr
    have he : ∃ j, P i d (traceView n b (length i d k)) r j := ⟨k,hk,rfl,hr⟩
    simp only [dif_pos he]
    obtain ⟨hj,hx,hy⟩ := he.choose_spec
    by_contra hne
    rcases lt_trichotomy he.choose k with hlt|heq|hgt
    · exact hn ⟨i,d,_,_,r,hlt,hj,hk,hx,hy,hr,hne⟩
    · exact hne (congrArg (answer n i d) heq)
    · exact hn ⟨i,d,_,_,r,hgt,hk,hj,hx.symm,hr,hy,Ne.symm hne⟩
  rintro ⟨i,d,k,l,r,_,hk,hl,he,hk',hl',hne⟩ ⟨rule,hr⟩
  apply hne
  rw [← hr i d _ hk r hk',← hr i d _ hl r hl',he]

/-- The comparisons that can be made ambiguous by the two resources
are witnessed by adjacent entries. The target need not avoid ties. -/
theorem failure (ho : n%2=1) (hm : Ordered n) :
    ¬ Reliable n b ε ↔ ∃ t, Needs n t ∧ b < dimension n t ∧
      value n (t+2) - value n t ≤ 2*ε := by
  rw [ambiguous]
  constructor
  · rintro ⟨i,d,k,l,r,hlk,hk,hl,he,hk',hl',hne⟩
    obtain ⟨j,hj,hj',hs⟩ := switch (f:=answer n i d) hlk.le hne
    refine ⟨_,⟨i,d,j,hl.earlier hj',rfl,hs⟩,?_,?_⟩
    · have ht : length i d k < length i d l := by unfold length; omega
      have hu := separated (b:=b) ho hk.legal.1 ht hl.legal.2
      have hv : b < dimension n (length i d k) :=
        lt_of_not_ge fun h => hu.mpr h he
      apply lt_of_lt_of_le hv
      exact increasing (le_trans (by decide : 1 ≤ 2) hk.legal.1)
        (by unfold length; omega) (hl.earlier hj'.le).legal.2
    have h₁ := hm i d k j (hl.earlier hj'.le) hj
    have h₂ := hm i d (j+1) l hl hj'
    rw [show length i d (j+1) = length i d j+2 by unfold length; omega] at h₂
    linarith [(abs_le.mp hk').2,(abs_le.mp hl').1]
  rintro ⟨_,⟨i,d,k,h,rfl,he⟩,hb,hg⟩
  have hk := h.earlier (k:=k) (by omega)
  have h₀ : length i d (k+1) = length i d k+2 := by unfold length; omega
  have hl : length i d k < length i d (k+1) := by omega
  have hr := hm i d k (k+1) h (by omega)
  rw [← h₀] at hg
  refine ⟨i,d,k,k+1,(value n (length i d k)+value n (length i d (k+1)))/2,
    by omega,hk,h,?_,?_,?_,he⟩
  · by_contra hn
    exact (not_le.mpr hb) ((separated ho hk.legal.1 hl h.legal.2).mp hn)
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

end Reversals.Cutoff
end
