import Phase.TotalCount

/-!
# Support relative to a previously prescribed instance

For one class per colour and prices (2,3,5), compare two legal prescriptions
on the same original endpoint problem. Both may already contain fixed bonds.
An extension adds an arbitrary batch, in any order. No assumption is made
about whether the first prescription has the original unpinned minimum.

This file proves the translation, counting, interval and exceptional-layer
claims in Section 6. The strict log-concavity argument is separate.
-/

namespace Bicolor.Phase.Nested
open Routing Tile Edits Incidence
open Raw (Problem Edge links functions_iff fours)

set_option maxHeartbeats 1800000

variable {p : Problem} {w v : Locked p} {σ τ : Nat → Nat} {t s : Short}

/-- The second list contains the first up to a permutation. Both lists
already satisfy the endpoint and feasibility conditions of `Locked`. -/
def Extends (w v : Locked p) : Prop :=
  ∃ extra, v.pre.Perm (w.pre ++ extra)

theorem Extends.respects (extn : Extends w v) (h : v.respects σ τ) :
    w.respects σ τ := by
  obtain ⟨extra, add⟩ := extn
  obtain ⟨f, cs, k⟩ := h
  exact ⟨f, extra ++ cs, by rw [← List.append_assoc]; exact k.trans (add.append_right _)⟩

variable (a : Data w) (b : Data v)

/-- The two entries of the offset vector in the paper, including both
frozen cycles and direct closures. -/
def base2 := (report a.frozen).k + s1 a.tiles
def base4 := (report a.frozen).v + s3 a.tiles

/-- Layer `t` before the extension and layer `s` afterwards have equal
physical common-edge and four-cycle counts. -/
def Matches (t s : Short) : Prop :=
  base2 a + t.k = base2 b + s.k ∧ base4 a + fours t = base4 b + fours s

/-- Keep each labelled pair of bijections once, in its canonical table
order. Only the earlier layer and the later feasibility test are used. -/
def survivors (v : Locked p) (t : Short) (xs : List Edge) : Prop :=
  ∃ σ τ, v.respects σ τ ∧ a.member t σ τ ∧ xs = links p σ τ

def Supported (v : Locked p) (t : Short) : Prop := ∃ xs, survivors a v t xs

theorem monotone (extn : Extends w v) : a.value ≤ b.value := by
  obtain ⟨i, ⟨σ, τ, r, g⟩, e⟩ := b.functions.2
  rw [← e]
  exact a.functions.1 i ⟨σ, τ, extn.respects r, g⟩

theorem same_counts (m : a.member t σ τ) (n : b.member s σ τ) :
    Matches a b t s := by
  obtain ⟨r, _, _, g, _, h⟩ := m
  obtain ⟨_, _, _, f, _, k⟩ := n
  have eq := Spectrum.readings g f (((functions_iff _ _ _).mp r.1).simple p.distinct)
  rw [report_append, report_append, h, k] at eq
  have i := congrArg Score.k eq
  have j := congrArg Score.v eq
  simp only [Data.readout, answer, direct, Book.result, namedShort, Score.short,
    Score.rest, Score.add_k, Score.add_v] at i j
  unfold Matches base2 base4
  omega

/-- For zero surcharge every later layer maps to exactly one earlier
layer, independently of the choice of a labelled representative. -/
theorem translate (extn : Extends w v) (e : b.value = a.value) (l : Listed b.stock s) :
    ∃ t, Listed a.stock t ∧ Matches a b t s ∧
      (∀ u, Listed a.stock u → Matches a b u s → u = t) ∧
      (∀ σ τ, b.member s σ τ → a.member t σ τ) := by
  have find {σ τ} (h : b.member s σ τ) :
      ∃ t, a.member t σ τ ∧ Listed a.stock t ∧ Matches a b t s := by
    have q := (b.member_ok h).2
    rw [e] at q
    obtain ⟨t, m⟩ := (a.decision (extn.respects h.1)).mp q
    exact ⟨t, m, (a.member_ok m).1, same_counts a b m h⟩
  obtain ⟨σ, τ, h⟩ := b.nonempty.mp l
  obtain ⟨t, _, r, k⟩ := find h
  have unique (u) (g : Listed a.stock u) (j : Matches a b u s) : u = t := by
    unfold Matches at j k
    exact g.unique r (by omega) (by omega)
  refine ⟨t, r, k, unique, ?_⟩
  intro σ τ m
  obtain ⟨u, g, d, f⟩ := find m
  rw [← unique u d f]
  exact g

theorem support (extn : Extends w v) :
    (v.respects σ τ ∧ a.member t σ τ) ↔
      b.value = a.value ∧ Listed a.stock t ∧
        ∃ s, b.member s σ τ ∧ Matches a b t s := by
  constructor
  · rintro ⟨r, m⟩
    obtain ⟨l, g⟩ := a.member_ok m
    obtain ⟨i, h, k⟩ := g.2
    have low := b.functions.1 i ⟨σ, τ, r, h⟩
    have e : b.value = a.value := Int.le_antisymm (k ▸ low) (monotone a b extn)
    rw [← e] at g
    obtain ⟨s, n⟩ := (b.decision r).mp g
    exact ⟨e, l, s, n, same_counts a b m n⟩
  · rintro ⟨e, l, s, n, k⟩
    obtain ⟨_, _, _, unique, all⟩ := translate a b extn e (b.member_ok n).1
    exact ⟨n.1, by rw [unique t l k]; exact all σ τ n⟩

theorem has_support (extn : Extends w v) (t : Short) :
    Supported a v t ↔
      b.value = a.value ∧ Listed a.stock t ∧
        ∃ s, Listed b.stock s ∧ Matches a b t s := by
  constructor
  · rintro ⟨_, σ, τ, r, m, _⟩
    obtain ⟨e, l, s, n, k⟩ := (support a b extn).mp ⟨r, m⟩
    exact ⟨e, l, s, (b.member_ok n).1, k⟩
  · rintro ⟨e, l, s, g, k⟩
    obtain ⟨σ, τ, n⟩ := b.nonempty.mp g
    obtain ⟨r, m⟩ := (support a b extn).mpr ⟨e, l, s, n, k⟩
    exact ⟨_, σ, τ, r, m, rfl⟩

/-- The equality is on labelled tables, not just on their cardinalities. -/
theorem tables (extn : Extends w v) (e : b.value = a.value)
    (l : Listed a.stock t) (g : Listed b.stock s) (k : Matches a b t s) :
    survivors a v t = Original.optimum b s := by
  funext xs
  apply propext
  rw [← Original.optimum_iff g]
  constructor
  · rintro ⟨σ, τ, r, m, rfl⟩
    obtain ⟨_, _, j, n, f⟩ := (support a b extn).mp ⟨r, m⟩
    have eq : j = s := by
      unfold Matches at f k
      exact (b.member_ok n).1.unique g (by omega) (by omega)
    subst j
    exact ⟨σ, τ, n, rfl⟩
  · rintro ⟨σ, τ, n, rfl⟩
    obtain ⟨r, m⟩ := (support a b extn).mpr ⟨e, l, s, n, k⟩
    exact ⟨σ, τ, r, m, rfl⟩

/-- A supported layer has exactly the positive count of a unique layer
of the more constrained instance. The other case has count zero. -/
theorem support_count (extn : Extends w v) (t : Short) :
    (¬Supported a v t ∧ Count (survivors a v t) 0) ∨
    (b.value = a.value ∧ Listed a.stock t ∧
      ∃ s, Listed b.stock s ∧ Matches a b t s ∧
        (∀ j, Listed b.stock j → Matches a b t j → j = s) ∧
        Count (survivors a v t) (Original.size b s) ∧ 0 < Original.size b s) := by
  by_cases h : Supported a v t
  · obtain ⟨e, l, s, g, k⟩ := (has_support a b extn t).mp h
    refine .inr ⟨e, l, s, g, k, ?_, ?_, Original.size_pos b g⟩
    · intro j d f
      unfold Matches at f k
      exact d.unique g (by omega) (by omega)
    · rw [tables a b extn e l g k]
      exact Original.counted b g
  · exact .inl ⟨h, Count.zero (fun xs m => h ⟨xs, m⟩)⟩

def start :=
  base4 a + fours (a.stock.regular 0) - (base4 b + fours (b.stock.regular 0))

theorem regular_index (x : Book) (i : Int) :
    Listed x (x.regular i) ↔ 0 ≤ i ∧ i ≤ x.width := by
  constructor
  · rintro (⟨j, z, t, h⟩ | ⟨_, h⟩)
    · have := Bicolor.Phase.regular_injective h
      omega
    · exact False.elim (Bicolor.Phase.regular_ne_alternate _ _ h)
  · rintro ⟨z, t⟩
    exact .inl ⟨i, z, t, rfl⟩

theorem regular_pairs (i j : Int) :
    Matches a b (a.stock.regular i) (b.stock.regular j) ↔
      base2 a + a.stock.k = base2 b + b.stock.k ∧ j = i - start a b := by
  simp only [Matches, start, fours, Book.regular, Short.h, Short.j]
  omega

/-- Explicit intersection of the old index range and the translated new
range. A mismatch in price or maximum common count gives no regular support. -/
theorem interval (extn : Extends w v) (i : Int) :
    Supported a v (a.stock.regular i) ↔
      b.value = a.value ∧ base2 a + a.stock.k = base2 b + b.stock.k ∧
      0 ≤ i ∧ i ≤ a.stock.width ∧ start a b ≤ i ∧ i ≤ start a b + b.stock.width := by
  rw [has_support a b extn, regular_index]
  constructor
  · rintro ⟨e, ⟨z, t⟩, s, l, m⟩
    rcases l with ⟨j, x, y, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨k, r⟩ := (regular_pairs a b i j).mp m
      exact ⟨e, k, z, t, by omega, by omega⟩
    · obtain ⟨_, h, k, _⟩ := translate a b extn e (first b.stock)
      have u := k.1
      have d := m.1
      rcases h with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
        simp only [Book.regular, Book.alternate] at u d <;> omega
  · rintro ⟨e, k, z, t, x, y⟩
    let j := i - start a b
    exact ⟨e, ⟨z, t⟩, _, .inl ⟨j, by unfold j; omega, by unfold j; omega, rfl⟩,
      (regular_pairs a b i j).mpr ⟨k, rfl⟩⟩

include b in
theorem no_holes (extn : Extends w v) {i j t : Int} (lo : i ≤ t) (hi : t ≤ j)
    (s : Supported a v (a.stock.regular i)) (z : Supported a v (a.stock.regular j)) :
    Supported a v (a.stock.regular t) := by
  rw [interval a b extn] at s z ⊢
  exact ⟨s.1, s.2.1, by omega, by omega, by omega, by omega⟩

/-- If an exceptional layer remains possible after the extension without
a surcharge, then the initial prescription has both kinds of layers and
both retain witnesses. -/
theorem twin_retained (extn : Extends w v) (e : b.value = a.value)
    (k : b.stock.Twin) :
    a.stock.Twin ∧ Supported a v (a.stock.regular 0) ∧ Supported a v a.stock.alternate := by
  have l : Listed b.stock b.stock.alternate := .inr ⟨k, rfl⟩
  obtain ⟨s, h, m, _⟩ := translate a b extn e (first b.stock)
  obtain ⟨t, r, n, _⟩ := translate a b extn e l
  have i := m.1
  have j := n.1
  have y : Supported a v s := (has_support a b extn s).mpr ⟨e, h, _, first b.stock, m⟩
  have x : Supported a v t := (has_support a b extn t).mpr ⟨e, r, _, l, n⟩
  rcases h with ⟨u, l₀, l₁, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases r with ⟨_, _, _, rfl⟩ | ⟨h', rfl⟩ <;>
    simp only [Book.regular, Book.alternate] at i j
  · omega
  · have := Bicolor.Phase.twin_width h'
    have hu : u = 0 := by omega
    refine ⟨h', ?_, x⟩
    rw [← hu]
    exact y
  · omega
  · omega

end Bicolor.Phase.Nested
