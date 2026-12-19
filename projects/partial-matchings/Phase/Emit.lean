import Phase.Addresses

/-! A junction contributes one concrete edge with the F endpoint first. Its graph and its two exposed names agree with both possible walk directions. -/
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

def shows (f : Nat → Piece) (a b : End) (e : Edge) :=
  face (kind f) a=pin true e.red ∧ face (kind f) b=pin false e.red ∧
    slot f a=e.atSide true ∧ slot f b=e.atSide false
def drawn (f : Nat → Piece) (p : Contact) (e : Edge) :=
  ∃ a b,edge p a b ∧ shows f a b e
def uses (f : Nat → Piece) (p : Contact) (es : List Edge) := ∀ e∈es,drawn f p e
def exposes (f : Nat → Piece) (a b : End) (e : Edge) :=
  e.edge=E (slot f a) (slot f b) ∧
    ∀ s,U (e.atSide s)=(postAt f a).ports s+(postAt f b).ports s

theorem uses.append (a : uses f p es) (b : uses f p ds) : uses f p (es++ds) :=
  fun e u => (List.mem_append.mp u).elim (a e) (b e)

theorem uses.push (a : uses f p es) (b : drawn f p e) : uses f p (e::es) := by
  intro i m
  rcases List.mem_cons.mp m with rfl|h
  · exact b
  · exact a _ h

theorem shows.exposes (v : shows f a b e) : exposes f a b e := by
  obtain ⟨i,j,g,h⟩ := v
  constructor
  · rw [g,h];rfl
  · intro s
    unfold postAt
    rw [i,j,g,h]
    cases s <;> simp [tag,post]

theorem exposes.inv (v : exposes f a b e) : exposes f b a e :=
  ⟨v.1.trans (sym _ _),fun s => (v.2 s).trans (gc _ _)⟩

theorem make_edge (x : face (kind f) a=pin true i) (y : face (kind f) b=pin false i) :
    ∃ e,shows f a b e := by
  refine ⟨⟨i,(slot f a).id,(slot f b).id⟩,x,y,?_,?_⟩
  · rw [←pin_colour x];rfl
  · rw [←pin_colour y];rfl

theorem emit (k : Fit (kind f) l p) (u : edge p a b) :
    ∃ e,drawn f p e ∧ exposes f a b e := by
  obtain ⟨_,_,s,c,h,m⟩ := k.ok u
  cases s
  · obtain ⟨e,g⟩ := make_edge m h
    exact ⟨e,⟨_,_,k.flip u,g⟩,g.exposes.inv⟩
  · obtain ⟨e,g⟩ := make_edge h m
    exact ⟨e,⟨_,_,u,g⟩,g.exposes⟩

theorem same_colour (k : Fit (kind f) l p) (u : edge p a b) :
    (slot f a).c=(slot f b).c := by
  obtain ⟨_,_,_,_,e,v⟩ := k.ok u
  exact (pin_colour e).trans (pin_colour v).symm

theorem fixed_body (k : Fit (kind f) l p) (u : edge p a b) :
    (postAt f a).body=0 ∧ (postAt f b).body=0 := by
  obtain ⟨_,_,_,_,e,v⟩ := k.ok u
  simp [postAt,e,v,tag,post]

theorem no_slot (g : face (kind f) a=free i) :
    (postAt f a).body=U (slot f a) ∧ ∀s,(postAt f a).ports s=0 := by
  simp [postAt,g,tag,solid]

theorem holes_both (es ds : List Edge) (s : Bool) :
    holes (ends (es++ds) s)=holes (ends es s)+holes (ends ds s) := by
  simp [Raw.ends,holes_app]

theorem holes_single (e : Edge) (es : List Edge) (s : Bool) :
    holes (ends (e::es) s)=U (e.atSide s)+holes (ends es s) := rfl

end
end Bicolor.Phase.Original
