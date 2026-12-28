import Reversals.Cutoff

/-! # Exact adaptive query complexity on a fixed list

A strategy may query the multiplicity of any length. Later choices
depend on all previous replies. The response class includes ties. -/

noncomputable section
namespace Reversals.Queries
open Cutoff Scan Finset
open scoped Classical
set_option maxHeartbeats 1400000
abbrev Sign := Bool × Bool

/-- A decision tree with at most b queries on any path. The branch for
an impossible reply has the empty candidate set and may stop at once. -/
inductive Plan (f : ℕ → Sign) (read : ℕ → ℕ → ℕ) : ℕ → Finset ℕ → Prop
  | done {b A} (c : Sign) (h : ∀ k ∈ A, f k = c) : Plan f read b A
  | ask {b A} (q : ℕ) (next : ∀ r, Plan f read b (A.filter fun k => read k q = r)) :
      Plan f read (b+1) A

variable {A : Finset ℕ} {f : ℕ → Sign} {read : ℕ → ℕ → ℕ} {b n i d k l q : ℕ}

def Single (A : Finset ℕ) (read : ℕ → ℕ → ℕ) :=
  ∀ q, ∀ k ∈ A, ∀ l ∈ A, read k q ≠ 0 → read l q ≠ 0 → k = l

def Reach (A : Finset ℕ) (read : ℕ → ℕ → ℕ) :=
  ∀ k ∈ A, ∃ q, read k q ≠ 0

def others (f : ℕ → Sign) (A : Finset ℕ) (c : Sign) := A.filter fun k => f k ≠ c

theorem zero_path (h : Plan f read b A) (hs : Single A read) :
    ∃ c, (others f A c).card ≤ b := by
  induction h with
  | @done b A c h =>
    refine ⟨c,?_⟩
    have he : others f A c = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨k,hk⟩
      exact (mem_filter.mp hk).2 (h k (mem_filter.mp hk).1)
    simp [he]
  | @ask b A q next ih =>
    obtain ⟨c,hc⟩ := ih 0 (fun p k hk l hl =>
      hs p k (mem_filter.mp hk).1 l (mem_filter.mp hl).1)
    let E := A.filter fun k => read k q ≠ 0
    have hE : E.card ≤ 1 := by
      apply card_le_one.mpr
      intro k hk l hl
      exact hs q k (mem_filter.mp hk).1 l (mem_filter.mp hl).1
        (mem_filter.mp hk).2 (mem_filter.mp hl).2
    refine ⟨c,?_⟩
    have he : others f A c ⊆ others f (A.filter fun k => read k q = 0) c ∪ E := by
      intro k hk
      obtain ⟨ha,hb⟩ := mem_filter.mp hk
      by_cases hq : read k q = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hq⟩,hb⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ha,hq⟩)
    exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add hc hE))

theorem default_rule (c : Sign) (hs : Single A read) (hr : Reach A read)
    (hc : (others f A c).card ≤ b) : Plan f read b A := by
  induction b generalizing A with
  | zero =>
    apply Plan.done c
    intro k hk
    by_contra hn
    have hp := card_pos.mpr (show (others f A c).Nonempty from
      ⟨k,mem_filter.mpr ⟨hk,hn⟩⟩)
    omega
  | succ b ih =>
    by_cases h : ∀ k ∈ A, f k = c
    · exact Plan.done c h
    push_neg at h
    obtain ⟨k,hk,he⟩ := h
    obtain ⟨q,hq⟩ := hr k hk
    apply Plan.ask q
    intro r
    by_cases hz : r = 0
    · subst r
      apply ih (fun p k' hk' l hl =>
        hs p k' (mem_filter.mp hk').1 l (mem_filter.mp hl).1)
        (fun l hl => hr l (mem_filter.mp hl).1)
      have hlt : others f (A.filter fun l => read l q = 0) c ⊂ others f A c := by
        refine ⟨?_,?_⟩
        · intro l hl
          obtain ⟨ha,hb⟩ := mem_filter.mp hl
          exact mem_filter.mpr ⟨(mem_filter.mp ha).1,hb⟩
        · intro hf
          exact hq (mem_filter.mp (mem_filter.mp
            (hf (show k ∈ others f A c from mem_filter.mpr ⟨hk,he⟩))).1).2
      have := card_lt_card hlt
      omega
    apply Plan.done (f k)
    intro l hl
    obtain ⟨ha,hb⟩ := mem_filter.mp hl
    exact congrArg f (hs q l ha k hk (hb.symm ▸ hz) hq)

def cost (A : Finset ℕ) (f : ℕ → Sign) :=
  A.card - (univ : Finset Sign).sup fun c => (A.filter fun k => f k = c).card

theorem optimal (hs : Single A read) (hr : Reach A read) :
    Plan f read b A ↔ cost A f ≤ b := by
  unfold cost
  constructor
  · intro h
    obtain ⟨c,hc⟩ := zero_path h hs
    have h1 := Finset.le_sup (f := fun u => (A.filter fun k => f k = u).card)
      (mem_univ c)
    dsimp only at h1
    have h2 : (A.filter fun k => f k = c).card + (others f A c).card = A.card :=
      filter_card_add_filter_neg_card_eq_card (s := A) (fun k => f k = c)
    omega
  intro h
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_eq_sup _ (univ_nonempty : (univ : Finset Sign).Nonempty)
    (fun u => (A.filter fun k => f k = u).card)
  rw [hc] at h
  apply default_rule c hs hr
  have h2 : (A.filter fun k => f k = c).card + (others f A c).card = A.card :=
    filter_card_add_filter_neg_card_eq_card (s := A) (fun k => f k = c)
  omega

def listAt (n i d : ℕ) := (range n).filter (Valid n i d)

theorem listed : k ∈ listAt n i d ↔ Valid n i d k := by
  rw [listAt,mem_filter,mem_range]
  exact and_iff_right_of_imp fun h => by unfold Valid Cutoff.length at h; omega

def reply (n i d k q : ℕ) := m (shape (opponent n (Cutoff.length i d k))) q

theorem nonzero (h : Valid n i d k) :
    reply n i d k q ≠ 0 ↔ q = Cutoff.length i d k ∨ q = n-2*Cutoff.length i d k := by
  rw [reply,shape_at h.legal.1 h.legal.2,multiplicity]
  simp only [repeated]
  split_ifs <;> omega

theorem single (n i d : ℕ) : Single (listAt n i d) (reply n i d) := by
  intro q k hk l hl h1 h2
  have hk' := listed.mp hk
  have hl' := listed.mp hl
  rw [nonzero hk'] at h1
  rw [nonzero hl'] at h2
  unfold Valid Cutoff.length at *
  omega

theorem arbitrary (n i d b : ℕ) :
    Plan (answer n i d) (reply n i d) b (listAt n i d) ↔
      cost (listAt n i d) (answer n i d) ≤ b := by
  apply optimal (single n i d)
  intro k hk
  exact ⟨_,(nonzero (listed.mp hk)).mpr (Or.inl rfl)⟩

end Reversals.Queries
end
