import Phase.SewPath

/-! Rebuild the actual endpoint graph of a given labelled scheme, preserving the entire charge profile and the exact two boundary lists. -/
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

open Edits
def realizes (f : Nat → Piece) (p : Contact) (l : List Nat) (u : Score) :=
  ∃ es z,uses f p es ∧ (∀s,(panel f l).ports s=holes (ends es s)) ∧
    Parts ((panel f l).body+bonds es) z ∧ report z=u

theorem line (w : Fit (kind f) s p) (h : Strand p l a b)
    (u : face (kind f) a=free i) (v : face (kind f) b=free j) :
    realizes f p l (Score.rest (Raw.ov i j) 0) := by
  obtain ⟨r⟩ := stitch w h
  refine ⟨r.es,[.P r.n],r.selected,?_,?_,?_⟩
  · intro s
    rw [r.slots,(no_slot u).2,(no_slot v).2]
    simp
  · rw [r.graph,(no_slot u).1,(no_slot v).1]
    exact .line r.path
  · have t := r.path.parity
    have m : (r.n:Int)%2=Raw.ov i j := by
      rw [←free_colour u,←free_colour v]
      unfold Raw.ov
      cases e : (slot f a).c <;> cases g : (slot f b).c <;> simp [e,g] at t ⊢ <;> omega
    simp [report,Raw.tiny,square,oddP,big,total,m,Score.rest]

theorem loop (w : Fit (kind f) s p) (h : Strand p l a b) (k : edge p b a) :
    realizes f p l (.circle (mass (l.map (kind f)))) := by
  obtain ⟨r⟩ := stitch w h
  obtain ⟨e,v,z⟩ := emit w (w.flip k)
  have j := same_colour w (w.flip k)
  have f₀ := fixed_body w k
  have z₁ := r.path.parity
  rw [if_pos j] at z₁
  have g : r.n=2*(r.n/2)+1 := by omega
  refine ⟨e::r.es,[.C (r.n/2)],r.selected.push v,?_,?_,?_⟩
  · intro t
    rw [r.slots,holes_single,z.2];ac_rfl
  · rw [bonds,z.1,show ∀ x y z:G,x+(y+z)=y+(x+z) by intros;ac_rfl,r.graph,f₀.1,f₀.2]
    simp
    have a := r.path
    rw [g] at a
    exact .cycle a j
  · have m : mass (l.map (kind f))=2*((r.n/2:Nat):Int)+2 := by rw [r.measure];omega
    rw [m]
    generalize r.n/2=n
    match n with
    | 0 | 1 => rfl
    | m+2 => rw [Score.circle,if_neg (by omega),if_neg (by omega)];rfl

theorem rebuild (w : Fit (kind f) s p) (o : Scheme (kind f) p l u) : realizes f p l u := by
  induction o with
  | nil => exact ⟨[],[],by simp [uses],fun _ => rfl,by simp [panel,addPieces,bonds];exact .nil,rfl⟩
  | line k u v => exact line w k u v
  | ring k u => exact loop w k u
  | perm e _ k => unfold realizes;rw [←panel_perm e];exact k
  | add _ _ i j =>
    obtain ⟨a,x,h,g,v,rfl⟩ := i
    obtain ⟨b,y,l,t,u,rfl⟩ := j
    refine ⟨a++b,x++y,h.append l,?_,?_,report_append _ _⟩
    · intro s;rw [panel_sum,dp,g,t,holes_both]
    · rw [panel_sum,db,bonds_app,show ∀a b c d:G,a+b+(c+d)=a+c+(b+d) by intros;ac_rfl]
      exact v.plus u

theorem filled (F : Frame A) (h : paid (kind F.f) F.ids u p) :
    ∃ es z,w.fills es ∧ uses F.f p es ∧ Parts (full m.f m.g (w.pre++es)) (A.frozen++z) ∧ report z=u := by
  obtain ⟨es,z,y,k,j,e⟩ := rebuild h.1 h.2
  rw [F.stock] at k j
  refine ⟨es,z,⟨holes_perm ((k true).symm.trans A.left),holes_perm ((k false).symm.trans A.right)⟩,y,?_,e⟩
  rw [show full m.f m.g (w.pre++es)=full m.f m.g w.pre+bonds es by simp [full,bonds_app,ga],
    A.graph,ga];exact A.components.plus j

end
end Bicolor.Phase.Original
