import Phase.Bijection

/-! Renaming is a bijection of matchings. It transports both the actual component spectrum and the undirected constraints. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

theorem bijective_count {α β : Type} {P : α → Prop} {Q : β → Prop} {n : Int}
    (w : Count P n) (f : α → β) (g : β → α)
    (e : ∀ x,P x → Q (f x) ∧ g (f x)=x)
    (v : ∀ y,Q y → P (g y) ∧ f (g y)=y) : Count Q n := by
  obtain ⟨l,h,rfl⟩ := w
  refine ⟨l.map f,⟨map_distinct h.distinct ?_,?_⟩,by simp⟩
  · intro x i y j z
    exact (e x ((h.covers _).mp i)).2.symm.trans
      ((congrArg g z).trans (e y ((h.covers _).mp j)).2)
  · intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨x,m,rfl⟩
      exact (e x ((h.covers _).mp m)).1
    · intro d
      exact ⟨g y,(h.covers _).mpr (v y d).1,(v y d).2⟩

def rename (r : List Nat) (g : Nat → Nat) (p : Contact) : Contact :=
  fun x i y j => x∈r ∧ y∈r ∧ p (g x) i (g y) j

def shiftEnd (f : Nat → Nat) (a : End) : End := (f a.1,a.2)

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {k₀ : Nat → Tile} {f g : Nat → Nat}
namespace Iso
variable (h : Iso t l k₀ r f g)
include h

theorem undo (w : Fit t l p) : rename l f (rename r g p)=p := by
  funext x i y j
  apply propext
  constructor
  · rintro ⟨a,b,_,_,e⟩
    rwa [h.left x a,h.left y b] at e
  · intro e
    obtain ⟨a,b,_⟩ := w.ok (a:=(x,i)) (b:=(y,j)) e
    exact ⟨a,b,h.toR a,h.toR b,by simp only [h.left x a,h.left y b,e]⟩

theorem bond (w : Fit t l p) (e : edge p a b) :
    edge (rename r g p) (shiftEnd f a) (shiftEnd f b) := by
  obtain ⟨x,y,_⟩ := w.ok e
  exact ⟨h.toR x,h.toR y,by simp only [shiftEnd,h.left _ x,h.left _ y];exact e⟩

theorem labels (m : a.1∈l) : face k₀ (shiftEnd f a)=face t a := by
  simp [face,shiftEnd,h.kind _ m]

theorem fit (w : Fit t l p) (n : r.Nodup) : Fit k₀ r (rename r g p) := by
  refine ⟨n,fun {a b} e => ⟨e.2.1,e.1,w.flip (a:=shiftEnd g a) (b:=shiftEnd g b) e.2.2⟩,?_,?_,?_⟩
  · intro a b e
    obtain ⟨_,_,m,c,q,v⟩ := w.ok (a:=shiftEnd g a) (b:=shiftEnd g b) e.2.2
    rw [h.inv.labels e.1] at q
    rw [h.inv.labels e.2.1] at v
    exact ⟨e.1,e.2.1,_,_,q,v⟩
  · intro a z c i j
    obtain ⟨b,u⟩ := w.hit (a:=shiftEnd g a) (h.toL i) ((h.inv.labels i).trans j)
    have b' := h.bond w u
    rw [show shiftEnd f (shiftEnd g a)=a from Prod.ext (h.right _ i) rfl] at b'
    exact ⟨_,b'⟩
  · intro a b c i j
    have u := w.one (a:=shiftEnd g a) (b:=shiftEnd g b) (c:=shiftEnd g c) i.2.2 j.2.2
    have e := congrArg (shiftEnd f) u
    rwa [show shiftEnd f (shiftEnd g b)=b from Prod.ext (h.right _ i.2.1) rfl,
         show shiftEnd f (shiftEnd g c)=c from Prod.ext (h.right _ j.2.1) rfl] at e

theorem strand (w : Fit t l p) (d : Strand p s a b) :
    Strand (rename r g p) (s.map f) (shiftEnd f a) (shiftEnd f b) := by
  induction d with
  | atom x i => exact .atom (f x) i
  | tie _ _ e a b => rw [List.map_append];exact .tie a b (h.bond w e)

theorem scheme (w : Fit t l p) (c : s⊆l) (d : Scheme t p s u) :
    Scheme k₀ (rename r g p) (s.map f) u := by
  induction d with
  | nil => exact .nil
  | line m a b =>
    exact .line (h.strand w m) ((h.labels (c m.ends.1)).trans a) ((h.labels (c m.ends.2)).trans b)
  | @ring s a b m e =>
    have v : (s.map f).map k₀=s.map t := by
      rw [List.map_map];exact List.map_congr_left (fun _ u => h.kind _ (c u))
    rw [←v];exact .ring (h.strand w m) (h.bond w e)
  | add _ _ x y =>
    rw [List.map_append]
    exact .add (x (fun _ u => c (List.mem_append_left _ u))) (y (fun _ u => c (List.mem_append_right _ u)))
  | perm e _ ih => exact .perm (e.map _) (ih (fun _ m => c (e.mem_iff.mp m)))

theorem accepts (n : r.Nodup) {i j : Int} (a : meets t l i j p) :
    meets k₀ r i j (rename r g p) ∧ rename l f (rename r g p)=p := by
  obtain ⟨w,u,e,c⟩ := a
  exact ⟨⟨h.fit w n,u,.perm h.forward (h.scheme w (fun _ a => a) e),c⟩,h.undo w⟩

end Iso

theorem same_count {q c a : Int} (n : l.Nodup) (m : r.Nodup) (h : (l.map t).Perm (r.map k₀))
    (z : Count (meets t l q c) a) : Count (meets k₀ r q c) a := by
  obtain ⟨f,g,e⟩ := matching_labels n m h
  exact bijective_count z (rename _ _) (rename _ _) (fun _ v => e.accepts m v)
    (fun _ v => e.inv.accepts n v)

end Bicolor.Phase.Labels
