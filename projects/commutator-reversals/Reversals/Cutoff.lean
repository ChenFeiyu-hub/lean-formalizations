import Reversals.Experiment

/-! # The least sufficient length cutoff

A rule receives the known target and only the permitted observations of
the opponent. The response encodes all three comparison signs. There
is no assumption of monotonicity of the scores or absence of ties. -/

noncomputable section
namespace Reversals.Cutoff
open Scan Experiment Finset
open scoped Classical
set_option maxHeartbeats 900000
variable {n i d k l q t u : ℕ} {α : Type*}

def length (i d k : ℕ) := i+d+1+2*k

def Valid (n i d k : ℕ) : Prop :=
  2 ≤ i ∧ i%2 = 0 ∧ 0 < d ∧ d%2 = 1 ∧
  3*length i d 1 < n ∧ 3*length i d k < n

theorem Valid.earlier (h : Valid n i d l) (hk : k ≤ l) : Valid n i d k := by
  unfold Valid length at *
  omega

theorem Valid.legal (h : Valid n i d k) :
    2 ≤ length i d k ∧ 3*length i d k < n := by
  unfold Valid length at *
  omega

def answer (n i d k : ℕ) : Bool × Bool :=
  let x := score n (target n i d)
  let y := score n (repeated n (length i d k))
  (decide (y < x), decide (x < y))

def Needs (n t : ℕ) : Prop :=
  ∃ i d k, Valid n i d (k+1) ∧ t = length i d k ∧ answer n i d k ≠ answer n i d (k+1)

theorem hit_needs (h : Success n i d k) : Needs n (length i d k) := by
  rcases h with ⟨hi,hi',hd,hd',hl,ha,hb⟩
  have he : length i d (k+1) = length i d k+2 := by unfold length; omega
  change 3*(length i d k+2) < n at hl
  change score n (repeated n (length i d k)) < score n (target n i d) at ha
  change score n (target n i d) < score n (repeated n (length i d k+2)) at hb
  refine ⟨i,d,k,⟨hi,hi',hd,hd',?_,by omega⟩,rfl,?_⟩
  · unfold length at *
    omega
  · simp [answer,he,ha,hb,not_lt_of_ge hb.le]

theorem Needs.bounds (h : Needs n t) :
    2 ≤ t ∧ 3*(t+2)<n ∧ t%2=0 := by
  obtain ⟨i,d,k,h,rfl,_⟩ := h
  unfold Valid length at *
  omega

def changes (n : ℕ) := (range n).filter (Needs n)

theorem mem_changes : t ∈ changes n ↔ Needs n t := by
  rw [changes,mem_filter,mem_range]
  exact and_iff_right_of_imp fun h => by have := h.bounds; omega

/-- This supremum uses 0 for an empty set. -/
def J (n : ℕ) := (changes n).sup id

theorem Needs.le (h : Needs n t) : t ≤ J n := le_sup (f := id) (mem_changes.mpr h)

theorem last_change (n : ℕ) : J n = 0 ∨ Needs n (J n) := by
  by_cases h : (changes n).Nonempty
  · obtain ⟨x,hx,he⟩ := exists_mem_eq_sup _ h id
    right
    change J n = x at he
    exact he.symm ▸ mem_changes.mp hx
  left
  rw [J,not_nonempty_iff_eq_empty.mp h,sup_empty]
  rfl

theorem bound (n : ℕ) : J n ≤ 2*((n-1)/6)-2 := by
  rcases last_change n with he|he
  · omega
  have := he.bounds
  omega

/-- No restriction on the time or information about the known target. -/
def Solves (n : ℕ) (view : ℕ → α) : Prop :=
  ∃ rule : ℕ → ℕ → α → Bool × Bool, ∀ i d k, Valid n i d k →
    rule i d (view (length i d k)) = answer n i d k

theorem fibers (view : ℕ → α) :
    Solves n view ↔ ∀ i d k l, Valid n i d k → Valid n i d l →
      view (length i d k) = view (length i d l) → answer n i d k = answer n i d l := by
  constructor
  · rintro ⟨rule,hr⟩ i d k l hk hl he
    rw [← hr i d k hk,← hr i d l hl,he]
  intro hv
  let P (i d : ℕ) (x : α) (k : ℕ) := Valid n i d k ∧ view (length i d k) = x
  refine ⟨fun i d x => if h : ∃ k, P i d x k then answer n i d h.choose
                            else (false,false),?_⟩
  intro i d k hk
  have h : ∃ j, P i d (view (length i d k)) j := ⟨k,hk,rfl⟩
  simp only [dif_pos h]
  exact hv i d _ _ h.choose_spec.1 hk h.choose_spec.2

theorem switch {f : ℕ → α} (hk : k ≤ l) (he : f k ≠ f l) :
    ∃ j, k ≤ j ∧ j < l ∧ f j ≠ f (j+1) := by
  induction l, hk using Nat.le_induction with
  | base => exact (he rfl).elim
  | succ l hk ih =>
    by_cases h : f k = f l
    · exact ⟨l,hk,by omega,fun e => he (h.trans e)⟩
    obtain ⟨j,hj,hj',hj''⟩ := ih h
    exact ⟨j,hj,by omega,hj''⟩

/-- For two distinct repeated lengths, separation is controlled by
the smaller one. Visible lengths form a prefix. -/
theorem criterion (view : ℕ → α) (vis : ℕ → Prop)
    (mono : ∀ t u, 2 ≤ t → t ≤ u → 3*u < n → vis u → vis t)
    (test : ∀ t u, 2 ≤ t → t < u → 3*u < n → (view t ≠ view u ↔ vis t)) :
    Solves n view ↔ ∀ t, Needs n t → vis t := by
  rw [fibers]
  constructor
  · rintro hr t ⟨i,d,k,h,rfl,he⟩
    have hk := h.earlier (k:=k) (by omega)
    exact (test _ _ hk.legal.1 (show length i d k < length i d (k+1) by
      unfold length; omega) h.legal.2).mp fun e => he (hr i d _ _ hk h e)
  intro h
  have aux (i d k l : ℕ) (hk : Valid n i d k) (hl : Valid n i d l) (hkl : k ≤ l)
      (he : view (length i d k) = view (length i d l)) :
      answer n i d k = answer n i d l := by
    by_contra hn
    obtain ⟨j,hj,hj',hs⟩ := switch (f := answer n i d) hkl hn
    have hv := h _ ⟨i,d,j,hl.earlier hj',rfl,hs⟩
    have hjk : length i d k ≤ length i d j := by unfold length; omega
    have ht : length i d k < length i d l := by unfold length; omega
    have hjn := (hl.earlier hj'.le).legal
    exact (test _ _ hk.legal.1 ht hl.legal.2).mpr
      (mono _ _ hk.legal.1 hjk hjn.2 hv) he
  intro i d k l hk hl he
  rcases le_total k l with hkl|hkl
  · exact aux i d k l hk hl hkl he
  exact (aux i d l k hl hk hkl he.symm).symm

theorem legal (ht : 2 ≤ t) (hn : 3*t < n) : Admissible n 0 2 (repeated n t) := by
  simp only [Admissible,repeated]
  omega

def opponent (n t : ℕ) : G n :=
  if h : Admissible n 0 2 (repeated n t) then representative (Scan.partition h) else 1

theorem shape_at (ht : 2 ≤ t) (hn : 3*t < n) :
    shape (opponent n t) = Scan.partition (legal ht hn) := by
  rw [opponent,dif_pos (legal ht hn),shape_representative]

theorem first (ht : 2 ≤ t) (hlt : t < u) (hn : 3*u < n) :
    Detect.First (shape (opponent n t)) (shape (opponent n u)) t := by
  rw [shape_at ht (by omega),shape_at (by omega) hn]
  exact first_difference _ _ hlt

def prefixView (n q t : ℕ) (a : Fin q) := m (shape (opponent n t)) (a.val+1)

theorem visible (ht : 2 ≤ t) (hlt : t < u) (hn : 3*u < n) :
    prefixView n q t ≠ prefixView n q u ↔ t ≤ q := by
  constructor
  · intro h
    by_contra! hq
    apply h
    funext a
    unfold prefixView
    rw [shape_at ht (by omega),shape_at (by omega) hn]
    rw [missing _ (by simp only [repeated]; omega),missing _ (by simp only [repeated]; omega)]
  · intro hq he
    have h := congrFun he (⟨t-1,by omega⟩ : Fin q)
    simp only [prefixView,show t-1+1=t by omega] at h
    exact (first ht hlt hn).diff h

theorem sufficient : Solves n (prefixView n q) ↔ J n ≤ q := by
  rw [criterion _ (fun t => t ≤ q) (by intros; omega)
    (fun _ _ ht hlt hn => visible ht hlt hn)]
  exact ⟨fun h => Finset.sup_le (f := id) fun t ht => h t (mem_changes.mp ht),fun h _ ht => ht.le.trans h⟩

theorem least (n : ℕ) : IsLeast {q : ℕ | Solves n (prefixView n q)} (J n) :=
  ⟨sufficient.mpr le_rfl, fun _ h => sufficient.mp h⟩

end Reversals.Cutoff
end
