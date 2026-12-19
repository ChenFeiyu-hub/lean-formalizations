import Phase.RawRanks

/-! The two uses of rank and select: all conditional optima, or the surviving part of a specified original layer. -/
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

def priced (m : Problem) (d : Int) (σ τ : Nat → Nat) := correct m σ τ d

def priceWays (d : Int) (w : Locked m) :=
  if (setup w).value=d then amount w else 0

theorem whole_family (w : Locked m) :
    family (priced m (setup w).value) w=whole (setup w) := by
  funext xs
  apply propext
  constructor
  · rintro ⟨σ,τ,h,p,rfl⟩
    exact ⟨_,_,h,rfl,p⟩
  · rintro ⟨σ,τ,h,rfl,p⟩
    exact ⟨_,_,h,p,rfl⟩

theorem price_counts (m : Problem) (d : Int) :
    Counts (fun w : Locked m => d≤(setup w).value) (priced m d) (priceWays d) := by
  constructor
  · exact fun _ h _ f => Int.le_trans h (price_step f)
  · intro w t
    change d≤(setup w).value at t
    unfold priceWays
    split
    next p => rw [← p,whole_family];exact amount_count w
    next p =>
      apply Count.zero
      rintro _ ⟨σ,τ,h,s,_⟩
      obtain ⟨i,r,k⟩ := s.2
      have u := (setup w).functions.1 i ⟨σ,τ,h,r⟩
      exact p (Int.le_antisymm (k ▸ u) t)

/-- An explicit block recursion. Each block's weight uses the
conditional count at the new pins if the price stays put, zero otherwise. -/
theorem rank_optimal (w : Locked m) :
    let d := (setup w).value
    priceWays d w=amount w ∧
    ranked (priceWays d) w (whole (setup w)) (numbered (priced m d) (priceWays d) w) := by
  intro d
  refine ⟨if_pos rfl,?_⟩
  rw [←whole_family]
  exact (price_counts m d).bijection (Int.le_refl _)

theorem support_number (u : Raw.Analysis m) (s : Short) (w : Locked m) :
    ∃ n,Count (survivors w u s) n := by
  obtain ⟨b,r,_⟩ := u.split.hidden.parts
  rcases support_count (setup w) u r s with a|⟨_,_,_,_,_,_,k,_⟩
  · exact ⟨_,a.2⟩
  · exact ⟨_,k⟩

def kept (u : Raw.Analysis m) (s : Short) (w : Locked m) :=
  (support_number u s w).choose

theorem kept_count (u : Raw.Analysis m) (s : Short) (w : Locked m) :
    Count (survivors w u s) (kept u s w) := (support_number u s w).choose_spec

theorem kept_values (u : Raw.Analysis m) (s : Short) (w : Locked m) {b : Edits.State}
    (r : Parts u.fixed b) :
    let A := setup w
    ((¬supported w u s ∧ kept u s w=0) ∨
      (A.value=u.cut.value ∧ Layer u.cut s ∧ ∃ h,Listed A.stock h ∧ shift A b h s ∧
        (∀ j,Listed A.stock j → shift A b j s → j=h) ∧
        kept u s w=size A h ∧ 0<kept u s w)) := by
  intro A
  rcases support_count A u r s with a|⟨e,v,t,o,p,z,k,y⟩
  · exact Or.inl ⟨a.1,(kept_count _ _ _).unique a.2⟩
  · have j := (kept_count _ _ _).unique k
    exact Or.inr ⟨e,v,t,o,p,z,j,by rw [j];exact y⟩

theorem kept_counts (u : Raw.Analysis m) (s : Short) :
    Counts (fun _ : Locked m => True) (Bicolor.Phase.Original u s) (kept u s) :=
  ⟨fun _ _ _ _ => trivial,fun _ _ => kept_count _ _ _⟩

theorem layer_row (u : Raw.Analysis m) (s : Short) {x : S} (a : x∈w.left) :
    total (fun e => kept u s (child w e)) (options w x)=kept u s w :=
  (kept_counts u s).sum trivial a

/-- At each step keep the same original signature. No reclassification
as the first or last of the conditional signatures is made. -/
theorem rank_layer (w : Locked m) (u : Raw.Analysis m) (s : Short) :
    ranked (kept u s) w (survivors w u s)
      (numbered (Bicolor.Phase.Original u s) (kept u s) w) :=
  (kept_counts u s).bijection trivial

end
end Bicolor.Phase.Original
