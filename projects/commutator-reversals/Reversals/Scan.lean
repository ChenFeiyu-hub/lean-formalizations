import Reversals.Types
import Mathlib.Tactic.Linarith

/-! # Strict exits from nested sets of cycle types

The order-theoretic statements work for any score on an individual cycle
type. All three lengths are present, including the length determined by n.
The constraint s applies to both successive differences. -/

set_option autoImplicit false
namespace Reversals

namespace Scan

variable {n s q p r : ℕ} {t w : Triple} {F : Triple → ℕ}

def last (n s : ℕ) := n / 3 - s

theorem nested (ht : Admissible n s q t) (hp : p ≤ q) : Admissible n s p t :=
  ⟨ht.1,hp.trans ht.2.1,ht.2.2⟩

theorem ceiling (ht : Admissible n s q t) : t.i ≤ last n s := by
  unfold Admissible at ht
  unfold last
  omega

theorem feasible (hq : 2 ≤ q) :
    (∃ u, Admissible n s q u) ↔ q ≤ last n s := by
  constructor
  · rintro ⟨u,hu⟩
    exact hu.2.1.trans (ceiling hu)
  · intro h
    unfold last at h
    exact ⟨⟨q,q+s,n-2*q-s⟩,by simp only [Admissible]; omega⟩

theorem min_feasible (hq : 2 ≤ q) (h : q ≤ last n s) :
    ∃ u, Admissible n s 2 u ∧ u.i = q := by
  unfold last at h
  exact ⟨⟨q,q+s,n-2*q-s⟩,by simp only [Admissible]; omega,rfl⟩

theorem two_cycles_impossible {a b c d : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) (hs : a+b = c+d) : ¬ b < c := by omega

/-- Having gone past the last competitor on the wrong side is insufficient
if a tie survives. This formulation keeps strictness on both sides. -/
def Exit (R : Triple → Triple → Prop) (n s : ℕ) (t : Triple) (q : ℕ) : Prop :=
  (∃ u, Admissible n s q u ∧ R u t) ∧
    (∀ u, Admissible n s (q+1) u → R t u)

abbrev Lower (F : Triple → ℕ) := Exit (fun a b => F a < F b)
abbrev Upper (F : Triple → ℕ) := Exit (fun a b => F b < F a)

variable {R : Triple → Triple → Prop}

theorem witness_length (hR : ∀ u v, R u v → ¬ R v u)
    (h : Exit R n s t q) (hw : Admissible n s q w) (hl : R w t) : w.i = q := by
  have ha := hw.2.1
  by_contra hn
  exact hR w t hl (h.2 w ⟨hw.1,by omega,hw.2.2⟩)

theorem exit_at_or_after (hR : ∀ u, ¬ R u u)
    (ht : Admissible n s 2 t) (h : Exit R n s t q) : t.i ≤ q := by
  by_contra hn
  exact hR t (h.2 t ⟨ht.1,by omega,ht.2.2⟩)

theorem one_direction (hR : ∀ u v, R u v → ¬ R v u)
    (h : Exit R n s t q) (h' : Exit R n s t p) : q = p := by
  rcases lt_trichotomy q p with l|e|g
  · obtain ⟨v,hv,hr⟩ := h'.1
    exact (hR v t hr (h.2 v (nested hv l))).elim
  · exact e
  · obtain ⟨v,hv,hr⟩ := h.1
    exact (hR v t hr (h'.2 v (nested hv g))).elim

theorem opposite_excluded (hq : 2 ≤ q) (q' : q < last n s) (p' : p < last n s)
    (h : Lower F n s t q) (h' : Upper F n s t p) : False := by
  obtain ⟨v,hv⟩ := (feasible (n:=n) (s:=s) (q:=max q p + 1) (by omega)).mpr (by omega)
  exact Nat.lt_asymm (h.2 v (nested hv (by omega))) (h'.2 v (nested hv (by omega)))

theorem unique_exit (hq : 2 ≤ q) (hp : 2 ≤ p) (q' : q < last n s) (p' : p < last n s)
    (h : Lower F n s t q ∨ Upper F n s t q)
    (h' : Lower F n s t p ∨ Upper F n s t p) : q = p := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact one_direction (fun _ _ => Nat.lt_asymm) h h'
  · exact (opposite_excluded hq q' p' h h').elim
  · exact (opposite_excluded hp p' q' h' h).elim
  · exact one_direction (fun _ _ => Nat.lt_asymm) h h'

theorem tie_blocks (hw : Admissible n s (q+1) w) (he : F w = F t) :
    ¬ (Lower F n s t q ∨ Upper F n s t q) := by
  rintro (h|h)
  · exact (Nat.ne_of_lt (h.2 w hw)) he.symm
  · exact (Nat.ne_of_lt (h.2 w hw)) he

def Minimizes (F : Triple → ℕ) (n s q : ℕ) (a : Triple) :=
  Admissible n s q a ∧ ∀ u, Admissible n s q u → F a ≤ F u

def Maximizes (F : Triple → ℕ) (n s q : ℕ) (a : Triple) :=
  Admissible n s q a ∧ ∀ u, Admissible n s q u → F u ≤ F a

theorem lower_iff {a b : Triple}
    (ha : Minimizes F n s q a) (hb : Minimizes F n s (q+1) b) :
    Lower F n s t q ↔ F a < F t ∧ F t < F b := by
  constructor
  · rintro ⟨⟨v,hv,hlt⟩,hall⟩
    exact ⟨lt_of_le_of_lt (ha.2 _ hv) hlt, hall b hb.1⟩
  · rintro ⟨hl,hr⟩
    exact ⟨⟨a,ha.1,hl⟩,fun v hv => lt_of_lt_of_le hr (hb.2 v hv)⟩

theorem upper_iff {a b : Triple}
    (ha : Maximizes F n s q a) (hb : Maximizes F n s (q+1) b) :
    Upper F n s t q ↔ F b < F t ∧ F t < F a := by
  constructor
  · rintro ⟨⟨v,hv,hlt⟩,hall⟩
    exact ⟨hall b hb.1, lt_of_lt_of_le hlt (ha.2 _ hv)⟩
  · rintro ⟨hl,hr⟩
    exact ⟨⟨a,ha.1,hr⟩,fun v hv => lt_of_le_of_lt (hb.2 v hv) hl⟩

/-- The two equal entries at the lower endpoint of an ordinary step. -/
def repeated (n q : ℕ) : Triple := ⟨q,q,n-2*q⟩

def evenCeil (q : ℕ) := q + q % 2

def Ordinary (F : Triple → ℕ) (n : ℕ) (t : Triple) (q : ℕ) :=
  t.j < q ∧ q+2 ≤ n/3 ∧ Lower F n 0 t q

def Hit (F : Triple → ℕ) (n : ℕ) (t : Triple) (r : ℕ) :=
  let q := t.j + 1 + 2*r
  3*(q+2) < n ∧ F (repeated n q) < F t ∧ F t < F (repeated n (q+2))

/-- The analytic inputs are displayed as premises. No uniqueness of minimizers
is needed for this reduction. -/
theorem ordinary_iff_hit (hn : n%2 = 1) (hj : t.j%2 = 1)
    (hmin : ∀ a, t.j < a → evenCeil a ≤ n/3 →
      Minimizes F n 0 a (repeated n (evenCeil a))) :
    Ordinary F n t q ↔ ∃ k, q = t.j + 1 + 2*k ∧ Hit F n t k := by
  constructor
  · rintro ⟨hjq,hqn,h⟩
    have hh := (lower_iff (t:=t) (hmin q hjq (by unfold evenCeil; omega))
      (hmin (q+1) (by omega) (by unfold evenCeil; omega))).mp h
    have hq : q%2 = 0 := by
      by_contra hg
      have he : evenCeil q = evenCeil (q+1) := by unfold evenCeil; omega
      rw [he] at hh
      exact Nat.lt_asymm hh.1 hh.2
    have eq : q = t.j + 1 + 2*((q-t.j-1)/2) := by omega
    refine ⟨(q-t.j-1)/2,eq,?_⟩
    dsimp [Hit]
    rw [← eq]
    rw [show evenCeil q = q by unfold evenCeil; omega,
        show evenCeil (q+1) = q+2 by unfold evenCeil; omega] at hh
    exact ⟨by omega,hh⟩
  · rintro ⟨k,rfl,hh⟩
    dsimp [Hit] at hh
    have h3 := hh.1
    refine ⟨by omega,by omega,?_⟩
    apply (lower_iff (hmin _ (by omega) (by unfold evenCeil; omega))
      (hmin _ (by omega) (by unfold evenCeil; omega))).mpr
    rw [show evenCeil (t.j+1+2*k) = (t.j+1+2*k) by unfold evenCeil; omega,
        show evenCeil (t.j+1+2*k+1) = (t.j+1+2*k)+2 by unfold evenCeil; omega]
    exact hh.2

theorem first_gap (hi : t.i%2 = 0) (hj : t.j%2 = 1) (hij : t.i ≤ t.j) :
    ∃ d, t.j = t.i+d ∧ 0 < d ∧ d%2 = 1 := by
  exact ⟨t.j-t.i,by omega,by omega,by omega⟩

theorem upper_offset (hi : t.i%2 = 0) (hij : t.i ≤ t.j)
    (hq : q%2 = 1) (hg : 2*t.j < q+t.i) :
    ∃! k, q = 2*t.j-t.i+1+2*k := by
  refine ⟨(q-(2*t.j-t.i)-1)/2,by omega,?_⟩
  intro k hk
  omega

end Scan
end Reversals
