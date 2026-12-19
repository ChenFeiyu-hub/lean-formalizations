import Phase.NextPin

/-! The block of optimal tables containing one named edge. The same summation works for any subset of a row when the target price is a common lower bound. -/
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

def amount (w : Locked m) :=
  total (size (setup w)) (layers (setup w).stock)

theorem amount_count (w : Locked m) :
    Count (whole (setup w)) (amount w) := (total_count w).2.1

theorem amount_pos (w : Locked m) : 0<amount w := by
  obtain ⟨u⟩ := Raw.analyze m
  exact (batch w u).2.2.2.2.1

/- Outside the finite row the value is unused. -/
open Classical in
def child (w : Locked m) (e : Edge) : Locked m :=
  if g : free w e then push w e g else w

def floorAt (w : Locked m) (e : Edge) := (setup (child w e)).value

theorem child_iff (g : free w e) :
    (child w e).respects σ τ ↔ w.respects σ τ ∧ e∈links m σ τ := by
  unfold child
  rw [dif_pos g,push_iff]

theorem price_step (g : free w e) : (setup w).value≤floorAt w e := by
  obtain ⟨i,⟨σ,τ,t,p⟩,h⟩ := (setup (child w e)).functions.2
  rw [floorAt,← h]
  exact (setup w).functions.1 i ⟨σ,τ,((child_iff g).mp t).1,p⟩

def atPrice (w : Locked m) (d : Int) (es : List Edge) :=
  ∃ σ τ,w.respects σ τ ∧ es=links m σ τ ∧ Minimum (Raw.Reaches (full m.f m.g es)) id d

def block (w : Locked m) (d : Int) (e : Edge) (es : List Edge) :=
  atPrice w d es ∧ e∈es

def mass (w : Locked m) (d : Int) (e : Edge) :=
  if floorAt w e=d then amount (child w e) else 0

variable {d₀ : Int} {x₀ : S} {L : List Edge}

theorem block_iff (g : free w e) : block w d₀ e es ↔ atPrice (child w e) d₀ es := by
  constructor
  · rintro ⟨⟨σ,τ,k,rfl,h⟩,b⟩
    exact ⟨σ,τ,(child_iff g).mpr ⟨k,b⟩,rfl,h⟩
  · rintro ⟨σ,τ,k,rfl,h⟩
    obtain ⟨a,b⟩ := (child_iff g).mp k
    exact ⟨⟨σ,τ,a,rfl,h⟩,b⟩

theorem floor_le (g : free w e) (v : block w d₀ e es) : floorAt w e≤d₀ := by
  obtain ⟨σ,τ,h,rfl,k⟩ := (block_iff g).mp v
  obtain ⟨i,r,q⟩ := k.2
  rw [← q]
  exact (setup (child w e)).functions.1 i ⟨σ,τ,h,r⟩

theorem block_count (g : free w e) (l : d₀≤floorAt w e) :
    Count (block w d₀ e) (mass w d₀ e) := by
  unfold mass
  split
  next k =>
    apply (amount_count (child w e)).congr
    intro xs
    rw [block_iff g,← k]
    rfl
  next k => exact Count.zero fun _ v => k (Int.le_antisymm (floor_le g v) l)

def selected (w : Locked m) (d : Int) (L es : List Edge) :=
  atPrice w d es ∧ ∃ e,e∈L ∧ e∈es

theorem selected_count (x : x₀∈w.left) (n : L.Nodup) (r : L⊆options w x₀)
    (b : ∀ e,e∈L → d₀≤floorAt w e) :
    Count (selected w d₀ L) (total (mass w d₀) L) := by
  obtain ⟨T,i,j⟩ := Count.rows L n (block w d₀) (mass w d₀)
    (fun e g => block_count (option_free x (r g)) (b e g))
  rw [← j]
  apply Count.transport T i.distinct (fun y v => y.2=v)
  · exact fun _ _ => ⟨_,rfl⟩
  · intro y
    constructor
    · rintro ⟨a,e,t,k⟩
      exact ⟨(e,y),(i.covers _).mpr ⟨t,a,k⟩,rfl⟩
    · rintro ⟨⟨e,z⟩,g,rfl⟩
      obtain ⟨o,k,h⟩ := (i.covers _).mp g
      exact ⟨k,e,o,h⟩
  · rintro ⟨h,y⟩ g ⟨u,y'⟩ k z r₁ r₂
    change y=z at r₁
    change y'=z at r₂
    subst y y'
    obtain ⟨o,⟨σ,τ,f,a,_⟩,s⟩ := (i.covers _).mp g
    obtain ⟨t,_,v⟩ := (i.covers _).mp k
    change z=links m σ τ at a
    subst z
    exact Prod.ext (row_unique f.1 (r o) (r t) s v) rfl
  · exact fun _ _ _ _ h k => h.symm.trans k

/-- Partition by the partner of a free socket. -/
theorem row_sum (x : x₀∈w.left) :
    total (mass w (setup w).value) (options w x₀)=amount w := by
  have k := selected_count x (options_nd w x₀) (fun _ d => d)
    (d₀:=(setup w).value) (fun _ g => price_step (option_free x g))
  refine Count.unique (k.congr ?_) (amount_count w)
  intro es
  constructor
  · exact fun v => v.1
  · rintro ⟨σ,τ,h,rfl,g⟩
    exact ⟨⟨σ,τ,h,rfl,g⟩,row_covers x h⟩

end
end Bicolor.Phase.Original
