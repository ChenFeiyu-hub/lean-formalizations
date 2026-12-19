import Phase.ReadEdge

/-! The physical pairing and the finite endpoint table determine one another. Equality ignores permutations of recorded edges and values of functions outside the declared ports. -/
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

theorem fits_equal (v : Fit t l p) (w : Fit t l q) (h : ∀a b,edge p a b → edge q a b) :
    p=q := by
  funext x i y j
  apply propext
  constructor
  · exact h (x,i) (y,j)
  · intro u
    obtain ⟨m,_,_,_,k,_⟩ := w.ok (a:=(x,i)) (b:=(y,j)) u
    obtain ⟨b,e⟩ := v.hit m k
    have eq := w.one (a:=(x,i)) (b:=(y,j)) u (h _ _ e)
    exact show edge p (x,i) (y,j) by rw [eq];exact e

theorem read_back {F : Frame A} (g : w.fills es) (v : Fit (kind F.f) F.ids p) (h : uses F.f p es) :
    F.pull es=p := by
  have z {a b} (t : F.forward es a b) : edge p a b := by
    obtain ⟨e,m,b₀⟩ := t
    obtain ⟨c,d,k,i⟩ := h _ m
    obtain ⟨u,v,_⟩ := v.ok k
    have j : F.corresponds e c d := ⟨u,v,i⟩
    obtain ⟨rfl,rfl⟩ := j.unique b₀
    exact k
  exact fits_equal (F.pull_fit g) v (fun _ _ a => a.elim z (fun k => v.flip (z k)))

theorem drawn_unique {F : Frame A} (v : Fit (kind F.f) F.ids p)
    {d : Edge} (u : drawn F.f p e) (g : drawn F.f p d) (b : e.atSide true=d.atSide true) : e=d := by
  obtain ⟨a,y,x,m,r,i,j⟩ := u
  obtain ⟨c,z,k,s,t,o,n⟩ := g
  have w := F.exact_name (i:=true) ⟨(v.ok x).1,_,m⟩ ⟨(v.ok k).1,_,s⟩ (i.trans (b.trans o.symm))
  subst c
  have := v.one x k
  subst z
  exact same_edge b (j.symm.trans n)

theorem edge_subset {F : Frame A} (v : Fit (kind F.f) F.ids p)
    (m : w.fills es) (a : uses F.f p es) (n : w.fills ds) (b : uses F.f p ds) : es⊆ds := by
  intro e t
  have k := (m.1.trans n.1.symm).mem_iff.mp (List.mem_map_of_mem t)
  obtain ⟨d,r,z⟩ := List.mem_map.mp k
  exact drawn_unique v (b _ r) (a _ t) z ▸ r

theorem filled_unique {F : Frame A} (v : Fit (kind F.f) F.ids p)
    (m : w.fills es) (a : uses F.f p es) (n : w.fills ds) (b : uses F.f p ds) : es.Perm ds :=
  ext_perm (distinct_of_map ((filled_on m true).symm.nodup (bank_unique w true)))
    (distinct_of_map ((filled_on n true).symm.nodup (bank_unique w true)))
    (fun _ => ⟨fun z => edge_subset v m a n b z,fun z => edge_subset v n b m a z⟩)

theorem table_order (σ τ : Nat → Nat) (es : List Edge) (m : Problem)
    (h : (links m σ τ).Perm es) :
    es=(Raw.ends es true).map (Raw.cross σ τ) := by
  have k : ∀e∈es,Raw.cross σ τ (e.atSide true)=e := by
    intro e t
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr t)
    rfl
  rw [Raw.ends,List.map_map]
  conv => lhs;rw [←List.map_id es]
  exact List.map_congr_left fun e v => (k e v).symm

theorem canonical {σ' τ' : Nat → Nat}
    (h : (links m σ τ).Perm (links m σ' τ')) : links m σ τ=links m σ' τ' := by
  have u := table_order _ _ _ _ h
  rw [links,Raw.ends_left] at u
  exact u.symm

theorem tables_iff {σ' τ' : Nat → Nat} :
    links m σ τ=links m σ' τ' ↔
      (∀x∈Raw.names true m.f.boundary,σ x=σ' x) ∧
      (∀x∈Raw.names false m.f.boundary,τ x=τ' x) := by
  rw [links,links,List.map_inj_left]
  constructor
  · intro h
    constructor <;> intro x v <;> obtain ⟨⟨c,i⟩,k,rfl⟩ := List.mem_map.mp v <;>
      obtain ⟨t,w⟩ := List.mem_filter.mp k <;> have := h _ t <;>
      cases c <;> simp [Raw.cross] at w this ⊢ <;> assumption
  · rintro ⟨h,g⟩ ⟨c,x⟩ m
    cases c
    · have z := g x (List.mem_map.mpr ⟨⟨false,x⟩,List.mem_filter.mpr ⟨m,rfl⟩,rfl⟩)
      simp [Raw.cross,z]
    · have z := h x (List.mem_map.mpr ⟨⟨true,x⟩,List.mem_filter.mpr ⟨m,rfl⟩,rfl⟩)
      simp [Raw.cross,z]

end
end Bicolor.Phase.Original
