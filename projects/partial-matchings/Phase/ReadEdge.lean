import Phase.Rebuild

/-! Read the two addresses of each raw cross-edge from the disjoint finite boundary lists. -/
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

theorem at_side_colour (e : Edge) (s : Bool) : (e.atSide s).c=e.red := rfl

theorem filled_on (b : w.fills es) (s : Bool) : (Raw.ends es s).Perm (bank w s) := by
  cases s
  · exact b.2
  · exact b.1

theorem filled_once (b : w.fills es) {d : Edge} (x : e∈es) (y : d∈es) (s : Bool)
    (v : e.atSide s=d.atSide s) : e=d :=
  Raw.nd_inj ((filled_on b s).symm.nodup (bank_unique w s)) _ x _ y v

theorem same_edge {d : Edge} (x : e.atSide true=d.atSide true) (y : e.atSide false=d.atSide false) :
    e=d := by
  cases e;cases d; simp [Edge.atSide] at *;simp_all

namespace Frame
variable (F : Frame A)

def corresponds (e : Edge) (a b : End) :=
  a.1∈F.ids ∧ b.1∈F.ids ∧ shows F.f a b e

theorem corresponding (h : w.fills es) (i : e∈es) :
    ∃a b,F.corresponds e a b := by
  have z (s : Bool) : e.atSide s∈bank w s :=
    (filled_on h s).mem_iff.mp (List.mem_map_of_mem i)
  obtain ⟨a,⟨u,c,v⟩,k⟩ := F.on_bank.mp (z true)
  obtain ⟨b,⟨m,d,w⟩,g⟩ := F.on_bank.mp (z false)
  have t := pin_colour v
  have q := pin_colour w
  rw [k,at_side_colour] at t
  rw [g,at_side_colour] at q
  exact ⟨a,b,u,m,by rwa [t],by rwa [q],k,g⟩

variable {F : Frame A}
theorem corresponds.unique (h : F.corresponds e a b) (v : F.corresponds e c d) :
    a=c ∧ b=d :=
  ⟨F.exact_name (i:=true) ⟨h.1,_,h.2.2.1⟩ ⟨v.1,_,v.2.2.1⟩
      (h.2.2.2.2.1.trans v.2.2.2.2.1.symm),
   F.exact_name (i:=false) ⟨h.2.1,_,h.2.2.2.1⟩ ⟨v.2.1,_,v.2.2.2.1⟩
      (h.2.2.2.2.2.trans v.2.2.2.2.2.symm)⟩

variable (F : Frame A)
def forward (es : List Edge) (a b : End) := ∃e∈es,F.corresponds e a b
def pull (es : List Edge) : Contact := fun x i y j =>
  F.forward es (x,i) (y,j) ∨ F.forward es (y,j) (x,i)

variable {F : Frame A}
theorem forward.ok (u : F.forward es a b) :
    a.1∈F.ids ∧ b.1∈F.ids ∧ ∃ c,face (kind F.f) a=pin true c ∧ face (kind F.f) b=pin false c := by
  obtain ⟨_,_,i,j,x,y,_⟩ := u;exact ⟨i,j,_,x,y⟩

theorem forward.unique (h : w.fills es) (u : F.forward es a b) (v : F.forward es a c) : b=c := by
  obtain ⟨_,i,k⟩ := u
  obtain ⟨_,j,g⟩ := v
  have u := filled_once h i j true (k.2.2.2.2.1.symm.trans g.2.2.2.2.1)
  subst_vars;exact (k.unique g).2

theorem forward.back (h : w.fills es) (u : F.forward es b a) (v : F.forward es c a) : b=c := by
  obtain ⟨_,i,k⟩ := u
  obtain ⟨_,j,g⟩ := v
  have u := filled_once h i j false (k.2.2.2.2.2.symm.trans g.2.2.2.2.2)
  subst_vars;exact (k.unique g).1

theorem forward.exclude (u : F.forward es a b) (v : F.forward es c a) : False := by
  obtain ⟨_,_,_,h,_⟩ := u.ok
  obtain ⟨_,_,_,_,k⟩ := v.ok
  rw [h] at k;cases k

variable (F : Frame A)
theorem pull_fit (h : w.fills es) : Fit (kind F.f) F.ids (F.pull es) := by
  refine ⟨F.unique,fun e => Or.symm e,?_,?_,?_⟩
  · intro a b e
    rcases e with v|v
    · obtain ⟨i,j,_,k,g⟩ := forward.ok v
      exact ⟨i,j,true,_,k,g⟩
    · obtain ⟨i,j,_,k,g⟩ := forward.ok v
      exact ⟨j,i,false,_,g,k⟩
  · intro a s c m j
    have available : slot F.f a∈bank w s := F.on_bank.mpr ⟨_,⟨m,_,j⟩,rfl⟩
    obtain ⟨e,m₀,k⟩ := List.mem_map.mp ((filled_on h s).mem_iff.mpr available)
    obtain ⟨u,u₂,z⟩ := F.corresponding h m₀
    cases s
    · have y := F.exact_name (i:=false) ⟨m,_,j⟩ ⟨z.2.1,_,z.2.2.2.1⟩ (k.symm.trans z.2.2.2.2.2.symm)
      subst a;exact ⟨u,.inr ⟨_,m₀,z⟩⟩
    · have y := F.exact_name (i:=true) ⟨m,_,j⟩ ⟨z.1,_,z.2.2.1⟩ (k.symm.trans z.2.2.2.2.1.symm)
      subst a;exact ⟨u₂,.inl ⟨_,m₀,z⟩⟩
  · intro a b c e v
    change F.forward es a b ∨ F.forward es b a at e
    change F.forward es a c ∨ F.forward es c a at v
    rcases e with e|e <;> rcases v with v|v
    · exact e.unique h v
    · exact False.elim (e.exclude v)
    · exact False.elim (v.exclude e)
    · exact e.back h v

theorem pull_uses (h : w.fills es) : uses F.f (F.pull es) es := by
  intro e k
  obtain ⟨a,b,z⟩ := F.corresponding h k
  exact ⟨a,b,.inl ⟨_,k,z⟩,z.2.2⟩

end Frame

end
end Bicolor.Phase.Original
