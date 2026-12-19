import Phase.Partition

/-! A labelled inventory. We keep its names even when we take out a path or a short circuit. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

abbrev End := Nat × Bool
def face (t : Nat → Tile) (a : End) := endAt (t a.1) a.2
def edge (p : Contact) (a b : End) := p a.1 a.2 b.1 b.2
def cut (p : Contact) (l : List Nat) : Contact :=
  fun x i y j => x∈l ∧ p x i y j
def join (p q : Contact) : Contact := fun x i y j => p x i y j ∨ q x i y j
def inside (p : Contact) (l : List Nat) := ∀ a b, a.1∈l → edge p a b → b.1∈l
def small (p q : Contact) (l : List Nat) := ∀a b,a.1∈l → edge p a b → edge q a b

structure Fit (t : Nat → Tile) (l : List Nat) (p : Contact) : Prop where
  nd : l.Nodup
  flip : ∀ {a b}, edge p a b → edge p b a
  ok : ∀ {a b}, edge p a b → a.1∈l ∧ b.1∈l ∧
      ∃ s c,face t a=pin s c ∧ face t b=pin (!s) c
  hit : ∀ {a s c}, a.1∈l → face t a=pin s c → ∃ b,edge p a b
  one : ∀ {a b c}, edge p a b → edge p a c → b=c

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}

theorem unique {α : Type} {u v : List α} (h : (u++v).Nodup) :
    u.Nodup ∧ v.Nodup ∧ ∀a∈u,a∉v := by
  obtain ⟨a,b,d⟩ := List.pairwise_append.mp h
  exact ⟨a,b,fun x m k => d x m x k rfl⟩

theorem Fit.perm (h : Fit t l p) (e : l.Perm r) : Fit t r p where
  nd := e.nodup h.nd
  flip := h.flip
  ok := by
    intro a b u
    obtain ⟨v,w,z⟩ := h.ok u
    exact ⟨e.mem_iff.mp v,e.mem_iff.mp w,z⟩
  hit := fun m f => h.hit (e.mem_iff.mpr m) f
  one := h.one

theorem Fit.limit (h : Fit t l p) (m : r⊆l) (n : r.Nodup) (w : inside p r) : Fit t r (cut p r) := by
  refine ⟨n,fun {a b} e => ⟨w a b e.1 e.2,h.flip e.2⟩,
    fun {a b} e => ⟨e.1,w a b e.1 e.2,(h.ok e.2).2.2⟩,?_,fun b c => h.one b.2 c.2⟩
  intro a s c i j
  obtain ⟨y,q⟩ := h.hit (m i) j
  exact ⟨y,i,q⟩

theorem Fit.own (h : Fit t l p) : cut p l=p := by
  funext x i y j
  exact propext ⟨And.right,fun e => ⟨(h.ok (a:=(x,i)) (b:=(y,j)) e).1,e⟩⟩

theorem Fit.rest (h : Fit t (l++r) p) (c : inside p l) : inside p r := by
  intro a b v z
  rcases List.mem_append.mp (h.ok z).2.1 with k|k
  · exact False.elim ((unique h.nd).2.2 _ (c b a k (h.flip z)) v)
  · exact k

theorem Fit.split (h : Fit t (l++r) p) (w : inside p l) :
    Fit t l (cut p l) ∧ Fit t r (cut p r) ∧ join (cut p l) (cut p r)=p := by
  refine ⟨h.limit (List.subset_append_left _ _) (unique h.nd).1 w,
    h.limit (List.subset_append_right _ _) (unique h.nd).2.1 (h.rest w),?_⟩
  funext x i y j
  apply propext
  refine ⟨fun e => e.elim And.right And.right,fun e => ?_⟩
  exact (List.mem_append.mp (h.ok (a:=(x,i)) (b:=(y,j)) e).1).imp (fun m => ⟨m,e⟩) (fun m => ⟨m,e⟩)

theorem Fit.union (h : Fit t l p) (g : Fit t r q) (d : (l++r).Nodup) :
    Fit t (l++r) (join p q) := by
  refine ⟨d,fun e => Or.imp h.flip g.flip e,?_,?_,?_⟩
  · intro a b e
    rcases e with e|e
    · obtain ⟨m,n,k⟩ := h.ok e
      exact ⟨List.mem_append_left _ m,List.mem_append_left _ n,k⟩
    · obtain ⟨m,n,k⟩ := g.ok e
      exact ⟨List.mem_append_right _ m,List.mem_append_right _ n,k⟩
  · intro a s c m v
    rcases List.mem_append.mp m with m|m
    · obtain ⟨b,u⟩ := h.hit m v
      exact ⟨_,.inl u⟩
    · obtain ⟨b,u⟩ := g.hit m v
      exact ⟨_,.inr u⟩
  · intro a b c u v
    rcases u with u|u <;> rcases v with v|v
    · exact h.one u v
    · exact False.elim ((unique d).2.2 _ (h.ok u).1 (g.ok v).1)
    · exact False.elim ((unique d).2.2 _ (h.ok v).1 (g.ok u).1)
    · exact g.one u v

theorem combine_left (h : Fit t l p) (g : Fit t r q) (d : (l++r).Nodup) :
    cut (join p q) l=p := by
  funext x i y j
  apply propext
  refine ⟨fun e => e.2.elim id (fun k => False.elim ?_),fun e =>
    ⟨(h.ok (a:=(x,i)) (b:=(y,j)) e).1,.inl e⟩⟩
  exact (unique d).2.2 _ e.1 (g.ok (a:=(x,i)) (b:=(y,j)) k).1

theorem join_sym (p q : Contact) : join p q=join q p := by
  funext x i y j;apply propext;exact or_comm

theorem combine_right (h : Fit t l p) (g : Fit t r q) (d : (l++r).Nodup) :
    cut (join p q) r=q := by
  rw [join_sym];exact combine_left g h (List.perm_append_comm.nodup d)

theorem small.le (h : small p q l) (m : r⊆l) : small p q r :=
  fun a b v => h a b (m v)
theorem uncut : small (cut p l) p r := fun _ _ _ e => e.2
theorem localize : small p (cut p l) l := fun _ _ m e => ⟨m,e⟩
theorem small.perm (h : small p q l) (m : l.Perm r) : small p q r :=
  h.le (fun _ v => m.mem_iff.mpr v)

end Bicolor.Phase.Labels
