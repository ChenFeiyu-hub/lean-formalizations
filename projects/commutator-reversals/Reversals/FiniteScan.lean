import Reversals.Spacing

/-! # Exhaustive finite checks and their interface to an arbitrary score

All candidate sets are generated from the inequalities. The rows are used
only to look up values, never to define the candidate universe. -/

set_option autoImplicit false
namespace Reversals.Examples
open Scan
abbrev Rows := List (Triple × ℕ)

def candidates (n s q : ℕ) :=
  ((List.range' q (n/3+1-q)).flatMap fun i =>
    (List.range' i ((n-i)/2+1-i)).map fun j => (⟨i,j,n-i-j⟩ : Triple)).filter
    (fun t => decide (Admissible n s q t))

theorem candidates_exact {n s q : ℕ} {t : Triple} :
    t ∈ candidates n s q ↔ Admissible n s q t := by
  rw [candidates,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  unfold Admissible at h
  rw [List.mem_flatMap]
  refine ⟨t.i,List.mem_range'.mpr ⟨t.i-q,by omega,by omega⟩,?_⟩
  rw [List.mem_map]
  refine ⟨t.j,List.mem_range'.mpr ⟨t.j-t.i,by omega,by omega⟩,?_⟩
  simp only [show n-t.i-t.j = t.l by omega]

def record (E : Rows) (t : Triple) := E.find? fun p => decide (p.1 = t)
def reading (E : Rows) (t : Triple) : ℕ := ((record E t).map Prod.snd).getD 0
def known (E : Rows) (t : Triple) := (record E t).isSome

def Agrees (E : Rows) (f : Triple → ℕ) := ∀ p ∈ E, f p.1 = p.2

theorem read_correct {E : Rows} {t : Triple} {f : Triple → ℕ} (ha : Agrees E f)
    (ht : known E t = true) : f t = reading E t := by
  unfold known at ht
  unfold reading
  cases h : record E t with
  | none => simp [h] at ht
  | some p =>
    unfold record at h
    have he := List.find?_some h
    have hp : p.1 = t := of_decide_eq_true he
    rw [← hp]
    exact ha p (List.mem_of_find?_eq_some h)

def complete (E : Rows) (n s q : ℕ) := (candidates n s q).all (known E)

theorem covers {E : Rows} {n s q : ℕ} (hv : complete E n 0 q = true)
    {t : Triple} {r : ℕ} (hq : q ≤ r) (ht : Admissible n s r t) : known E t = true := by
  apply List.all_eq_true.mp hv
  apply candidates_exact.mpr
  unfold Admissible at *
  omega

def lowerCheck (f : Triple → ℕ) (n s : ℕ) (t : Triple) (q : ℕ) :=
  (candidates n s q).any (fun w => decide (f w < f t)) &&
    (candidates n s (q+1)).all (fun w => decide (f t < f w))

def upperCheck (f : Triple → ℕ) (n s : ℕ) (t : Triple) (q : ℕ) :=
  (candidates n s q).any (fun w => decide (f t < f w)) &&
    (candidates n s (q+1)).all (fun w => decide (f w < f t))

theorem lower_correct (f : Triple → ℕ) (n s : ℕ) (t : Triple) (q : ℕ) :
    lowerCheck f n s t q = true ↔ Lower f n s t q := by
  simp only [lowerCheck,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    decide_eq_true_eq,candidates_exact,Lower,Exit]

theorem upper_correct (f : Triple → ℕ) (n s : ℕ) (t : Triple) (q : ℕ) :
    upperCheck f n s t q = true ↔ Upper f n s t q := by
  simp only [upperCheck,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    decide_eq_true_eq,candidates_exact,Upper,Exit]

def late (f : Triple → ℕ) (n : ℕ) (t : Triple) (s : ℕ) :=
  (List.range' (t.j+1) (last n s - (t.j+1))).filter (lowerCheck f n s t)

theorem late_exact (f : Triple → ℕ) (n : ℕ) (t : Triple) (s q : ℕ) :
    q ∈ late f n t s ↔ t.j < q ∧ q < last n s ∧ Lower f n s t q := by
  rw [late,List.mem_filter,lower_correct,List.mem_range']
  constructor
  · rintro ⟨⟨a,ha,hq⟩,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨hj,hq,h⟩
    exact ⟨⟨q-t.j-1,by omega,by omega⟩,h⟩

/-- Only entries already in the table are required for the transfer. -/
theorem late_transfer {E : Rows} {n : ℕ} {t : Triple} {f : Triple → ℕ}
    (ha : Agrees E f) (ht : known E t = true) (hv : complete E n 0 (t.j+1) = true)
    (s q : ℕ) : q ∈ late (reading E) n t s ↔ q ∈ late f n t s := by
  rw [late_exact,late_exact]
  refine and_congr_right fun hj => and_congr_right fun _ => ?_
  unfold Lower Exit
  have h0 := read_correct ha ht
  refine and_congr (exists_congr fun w => and_congr_right fun hw => ?_)
    (forall_congr' fun w => forall_congr' fun hw => ?_)
  · simp only [h0,read_correct ha (covers hv hj hw)]
  · simp only [h0,read_correct ha (covers hv (Nat.le_succ_of_le hj) hw)]

theorem upper_transfer {E : Rows} {n s r q : ℕ} {t : Triple} {f : Triple → ℕ}
    (ha : Agrees E f) (ht : known E t = true) (hv : complete E n 0 r = true)
    (hr : r ≤ q) : Upper (reading E) n s t q ↔ Upper f n s t q := by
  unfold Upper Exit
  have h0 := read_correct ha ht
  refine and_congr (exists_congr fun w => and_congr_right fun hw => ?_)
    (forall_congr' fun w => forall_congr' fun hw => ?_)
  · simp only [h0,read_correct ha (covers hv hr hw)]
  · simp only [h0,read_correct ha (covers hv (Nat.le_succ_of_le hr) hw)]

def checksMin (f : Triple → ℕ) (n s q : ℕ) (a : Triple) :=
  decide (Admissible n s q a) && (candidates n s q).all (fun w => decide (a = w ∨ f a < f w))

def checksMax (f : Triple → ℕ) (n s q : ℕ) (a : Triple) :=
  decide (Admissible n s q a) && (candidates n s q).all (fun w => decide (a = w ∨ f w < f a))

theorem min_exact {f : Triple → ℕ} {n s q : ℕ} {a : Triple} (h : checksMin f n s q a) :
    Minimizes f n s q a ∧ ∀ t, Minimizes f n s q t → a = t := by
  simp only [checksMin,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    candidates_exact] at h
  constructor
  · refine ⟨h.1,fun u hu => ?_⟩
    rcases h.2 u hu with rfl|h'
    · exact le_rfl
    · exact h'.le
  exact fun t ht => (h.2 t ht.1).resolve_right (not_lt.mpr (ht.2 a h.1))

theorem max_exact {f : Triple → ℕ} {n s q : ℕ} {a : Triple} (h : checksMax f n s q a) :
    Maximizes f n s q a ∧ ∀ t, Maximizes f n s q t → a = t := by
  simp only [checksMax,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    candidates_exact] at h
  constructor
  · refine ⟨h.1,fun u hu => ?_⟩
    rcases h.2 u hu with rfl|h'
    · exact le_rfl
    · exact h'.le
  exact fun t ht => (h.2 t ht.1).resolve_right (not_lt.mpr (ht.2 a h.1))

end Reversals.Examples
