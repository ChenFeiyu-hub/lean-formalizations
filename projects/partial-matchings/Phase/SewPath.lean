import Phase.Emit

/-! Trace a labelled strand into a concrete raw path while accounting for every port at every step. Interior bonds are emitted exactly once. -/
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

structure Threaded (f : Nat → Piece) (p : Contact) (l : List Nat) (a b : End) where
  es : List Edge
  n : Nat
  g : G
  selected : uses f p es
  path : P (slot f a) (slot f b) n g
  measure : mass (l.map (kind f))=(n:Int)+1
  graph : (panel f l).body+bonds es=(postAt f a).body+(postAt f b).body+g
  slots : ∀s,(panel f l).ports s=holes (ends es s)+(postAt f a).ports s+(postAt f b).ports s

theorem single (f : Nat → Piece) (p : Contact) (x : Nat) (i : Bool) :
    Nonempty (Threaded f p [x] (x,i) (x,!i)) := by
  refine ⟨⟨[],(f x).k.len,(f x).g,by simp [uses],?_,?_,?_,?_⟩⟩
  · cases i
    · exact (f x).trace.flip
    · exact (f x).trace
  · simp [mass,total,kind]
  · cases i <;> simp [panel,addPieces,Piece.data,postAt,slot,face,kind,endAt,solid,bonds]
    ac_rfl
  · intro s
    rw [show panel f [x]=(f x).data by simp [panel,addPieces],data_ports]
    change _=(0:G)+_+_
    cases i <;> simp <;> try ac_rfl

theorem cat (m : Threaded f p l a b) (u : Threaded f p r c d)
    (w : Fit (kind f) s p) (v : edge p b c) :
    Nonempty (Threaded f p (l++r) a d) := by
  obtain ⟨e,g,y⟩ := emit w v
  have h := fixed_body w v
  refine ⟨⟨e::(m.es++u.es),_,_,(m.selected.append u.selected).push g,
    m.path.cat u.path (same_colour w v),?_,?_,?_⟩⟩
  · rw [List.map_append,mass_cat,m.measure,u.measure];omega
  · rw [panel_sum,db,bonds,bonds_app,y.1]
    rw [show ∀x y z i j:G,x+y+(z+(i+j))=(x+i)+(y+j)+z by intros;ac_rfl,m.graph,u.graph,h.1,h.2]
    simp;ac_rfl
  · intro k
    rw [panel_sum,dp,m.slots,u.slots,holes_single,holes_both,y.2]
    ac_rfl

theorem stitch (w : Fit (kind f) s p) (h : Strand p l a b) :
    Nonempty (Threaded f p l a b) := by
  induction h with
  | atom x i => exact single f p x i
  | tie _ _ e x y =>
    obtain ⟨j⟩ := x
    obtain ⟨k⟩ := y
    exact cat j k w e

end
end Bicolor.Phase.Original
