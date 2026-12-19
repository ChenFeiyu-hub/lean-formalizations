import Phase.BlockIndex

/-! Ordering a finite row and reading a zero-based index in consecutive partner blocks. The order is red before blue, then by increasing left and right names. -/
namespace Bicolor.Phase.Original
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Labels
open Raw (S G D P Edge U E Parts ends bonds holes agrees tag solid post ga gc d0 da zd dp db sym holes_app holes_row bonds_app Problem links Bij full)
noncomputable section

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
  {f : Nat → Piece} {m : Problem} {w : Locked m} {A : Data w} {e : Edge}
  {es ds : List Edge} {σ τ : Nat → Nat} {h : Short}

variable {V : (Nat → Nat) → (Nat → Nat) → Prop}
  {K : Locked m → Prop} {Y : Locked m → Int} {x₀ : S} {L : List Edge}
  {j₀ k₀ n₀ : Int}

variable {tail : List S} {e₁ : Edge} {p₀ : Int}

def questions (w : Locked m) := w.left.mergeSort fun a b =>
  if a.c=b.c then decide (a.id≤b.id) else a.c
def choices (w : Locked m) (x : S) :=
  (options w x).mergeSort fun a b => decide (a.b≤b.b)

theorem q_perm (w : Locked m) : (questions w).Perm w.left := List.mergeSort_perm _ _
theorem c_perm (w : Locked m) (x : S) : (choices w x).Perm (options w x) :=
  List.mergeSort_perm _ _

theorem q_empty : questions w=[] ↔ w.left=[] := by
  have h := q_perm w
  exact ⟨fun d => (d ▸ h : ([]:List S).Perm w.left).nil_eq.symm,
    fun d => (h.trans (List.Perm.of_eq d)).eq_nil⟩

theorem q_mem (a : questions w=x₀::tail) : x₀∈w.left :=
  (q_perm w).mem_iff.mp (by rw [a];exact .head _)

theorem choice_mem (b : e∈choices w x₀) : e∈options w x₀ := (c_perm _ _).mem_iff.mp b

theorem selected_free (a : questions w=x₀::tail) (b : e∈choices w x₀) : free w e :=
  option_free (q_mem a) (choice_mem b)

def sizes (Y : Locked m → Int) (w : Locked m) (e : Edge) := Y (child w e)

theorem Counts.sum_ordered (g : Counts K V Y) (h : K w) (a : questions w=x₀::tail) :
    total (sizes Y w) (choices w x₀)=Y w :=
  (total_perm _ (c_perm _ _)).trans (g.sum h (q_mem a))

theorem Counts.rows_ok (g : Counts K V Y) (h : K w) (a : questions w=x₀::tail) :
    ∀e,e∈choices w x₀ → 0≤sizes Y w e :=
  fun _ p => g.nonneg (g.step _ h _ (selected_free a p))

theorem distinct_choices (w : Locked m) (x : S) : (choices w x).Nodup :=
  (c_perm _ _).symm.nodup (options_nd _ _)

/-- The relational form of rank and select. Before a recursive step the
weights of earlier blocks are subtracted. The new problem fixes that
partner. There is only index zero at a valid terminal table. -/
inductive numbered (V : (Nat → Nat) → (Nat → Nat) → Prop)
    (Y : Locked m → Int) : Locked m → Int → List Edge → Prop where
  | last {w es} : w.left=[] → family V w es → numbered V Y w 0 es
  | next {w x tail i e j es} : questions w=x::tail → slotOf (sizes Y w) (choices w x) i e j →
      numbered V Y (child w e) j es → numbered V Y w i es

theorem numbered.valid (g : Counts K V Y) (h : K w)
    (u : numbered V Y w j₀ es) : family V w es ∧ 0≤j₀ ∧ j₀<Y w := by
  induction u with
  | last n a =>
    rw [g.one h n a]
    exact ⟨a,by decide,by decide⟩
  | next a p _ ih =>
    have t := selected_free a p.1
    have v := (family_child t).mp (ih (g.step _ h _ t)).1
    rw [← g.sum_ordered h a]
    exact ⟨v.1,p.range (g.rows_ok h a)⟩

end
end Bicolor.Phase.Original
