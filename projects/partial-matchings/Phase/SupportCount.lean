import Phase.EndpointCount

/-! The cardinality on each original optimal layer surviving a partial assignment. Zero and nonzero cases are both on labelled endpoint tables. -/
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

def survivors (w : Locked m) (u : Raw.Analysis m) (s : Short) (xs : List Edge) :=
  ∃ σ τ,w.respects σ τ ∧ Bicolor.Phase.Original u s σ τ ∧ xs=links m σ τ

theorem translates (A : Data w) (u : Raw.Analysis m) {b : Edits.State}
    (r : Parts u.fixed b) (e : A.value=u.cut.value) (o : Listed A.stock h)
    {s : Short} (i : Layer u.cut s) (a : shift A b h s) :
    survivors w u s=optimum A h := by
  funext xs
  apply propext
  rw [← optimum_iff o]
  constructor
  · rintro ⟨σ,τ,h₁,h₂,rfl⟩
    obtain ⟨_,_,v,k,p⟩ := (A.support u r s σ τ).mp ⟨h₁,h₂⟩
    have eq := A.injective (A.member_ok k).1 o p a
    subst v
    exact ⟨σ,τ,k,rfl⟩
  · rintro ⟨σ,τ,g,rfl⟩
    have k := (A.support u r s σ τ).mpr ⟨e,i,h,g,a⟩
    exact ⟨σ,τ,k.1,k.2,rfl⟩

theorem unsupported {u : Raw.Analysis m} {s : Short} (k : ¬supported w u s) :
    Exact [] (survivors w u s) := by
  refine ⟨by simp,?_⟩
  rintro xs
  constructor
  · simp
  · rintro ⟨σ,τ,a,b,_⟩
    exact (k ⟨σ,τ,a,b⟩).elim

theorem lost (A : Data w) (u : Raw.Analysis m) {b : Edits.State}
    (r : Parts u.fixed b) (e : A.value≠u.cut.value) (s : Short) :
    Count (survivors w u s) 0 := by
  exact ⟨[],unsupported (fun d => e ((A.has_support u r s).mp d).1),rfl⟩

theorem occurs (o : Listed A.stock h) :
    ∃ es,optimum A h es := by
  obtain ⟨σ,τ,z,a,_,b,d,k⟩ := A.physical h o
  exact ⟨_,σ,τ,a,rfl,k,_,d,by rw [report_append,b]⟩

theorem exists_number (A : Data w) (o : Listed A.stock h) :
    ∃ n,Count (optimum A h) n := by
  obtain ⟨r,k,_⟩ := layer_count A o
  obtain ⟨v,y,b⟩ := indexing r
  obtain ⟨L,t,_⟩ := labelled_count A o k b
  exact ⟨_,L,t,rfl⟩

open Classical in
def size (A : Data w) (h : Short) : Int :=
  if o : Listed A.stock h then (exists_number A o).choose else 0

theorem counted (A : Data w) (o : Listed A.stock h) :
    Count (optimum A h) (size A h) := by
  unfold size
  rw [dif_pos o]
  exact (exists_number A o).choose_spec

theorem size_pos (A : Data w) (o : Listed A.stock h) :
    0 < size A h := by
  obtain ⟨L,e,d⟩ := counted A o
  obtain ⟨xs,g⟩ := occurs o
  have := List.length_pos_of_mem ((e.covers xs).mpr g)
  omega

theorem size_formula (A : Data w) (o : Listed A.stock h) {r : List Tile}
    (k : (clean A.tiles).Perm (takeOut h.coupons++r))
    {v y : Codes} (b : indexed r v y) :
    size A h * weights A.stock h=
      Selection.H A.stock h*Incidence.value (parts r).1 v*Incidence.value (parts r).2 y := by
  obtain ⟨L,t,d⟩ := labelled_count A o k b
  rw [(counted A o).unique (n:=(L.length:Int)) ⟨L,t,rfl⟩]
  exact d

/-- A layer either has no survivor, or has exactly the count of a unique
translated conditional layer. The same integer works for every residual
decomposition and every pair of full direction enumerations. -/
theorem support_count (A : Data w) (u : Raw.Analysis m) {b : Edits.State}
    (r : Parts u.fixed b) (s : Short) :
    (¬supported w u s ∧ Count (survivors w u s) 0) ∨
    (A.value=u.cut.value ∧ Layer u.cut s ∧
      ∃ h, Listed A.stock h ∧ shift A b h s ∧
        (∀ j, Listed A.stock j → shift A b j s → j=h) ∧
        Count (survivors w u s) (size A h) ∧ 0<size A h) := by
  by_cases k : supported w u s
  · obtain ⟨e,i,h,o,p⟩ := (A.has_support u r s).mp k
    exact Or.inr ⟨e,i,h,o,p,fun _ g d => A.injective g o d p,
      (translates A u r e o i p).symm ▸ counted A o,size_pos A o⟩
  · exact Or.inl ⟨k,[],unsupported k,rfl⟩

end
end Bicolor.Phase.Original
