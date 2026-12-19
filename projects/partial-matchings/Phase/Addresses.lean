import Phase.Inventory

/-! Each leftover raw slot occurs at exactly one address on its own side. No indexing is dropped at a length-zero tile. -/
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

def live (f : Nat → Piece) (l : List Nat) (s : Bool) (a : End) :=
  a.1∈l ∧ ∃ c,face (kind f) a=pin s c

def point (t : Nat → Tile) (s : Bool) (a : End) : List End :=
  match face t a with
  | pin b _ => if s=b then [a] else []
  | free _ => []

def ports (f : Nat → Piece) (l : List Nat) (s : Bool) : List End :=
  l.flatMap (fun x => point (kind f) s (x,true)++point (kind f) s (x,false))

theorem mem_point : a∈point t i b ↔ a=b ∧ ∃ c,face t b=pin i c := by
  unfold point
  cases h : face t b with
  | free => simp
  | pin s c => cases s <;> cases i <;> simp

theorem mem_ports : a∈ports f l i ↔ live f l i a := by
  rw [ports,List.mem_flatMap]
  constructor
  · rintro ⟨x,h,v⟩
    rcases List.mem_append.mp v with v|v
    · obtain ⟨rfl,e⟩ := mem_point.mp v;exact ⟨h,e⟩
    · obtain ⟨rfl,e⟩ := mem_point.mp v;exact ⟨h,e⟩
  · rintro ⟨h,u⟩
    refine ⟨a.1,h,?_⟩
    rcases a with ⟨x,b⟩
    cases b
    · exact List.mem_append_right _ (mem_point.mpr ⟨rfl,u⟩)
    · exact List.mem_append_left _ (mem_point.mpr ⟨rfl,u⟩)

theorem point_holes (f : Nat → Piece) (s : Bool) (a : End) :
    (postAt f a).ports s=holes ((point (kind f) s a).map (slot f)) := by
  unfold postAt point
  cases h : face (kind f) a with
  | free => rfl
  | pin i c => cases s <;> cases i <;> simp [tag,post,holes]

theorem data_ports (f : Nat → Piece) (x : Nat) (s : Bool) :
    ((f x).data).ports s=(postAt f (x,true)).ports s+(postAt f (x,false)).ports s := by
  simp [Piece.data,dp,postAt,slot,face,kind,endAt,solid]

theorem port_holes (f : Nat → Piece) (l : List Nat) (s : Bool) :
    (panel f l).ports s=holes ((ports f l s).map (slot f)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show panel f (x::l)=(f x).data+panel f l from rfl,dp,data_ports,ih,point_holes,point_holes]
    simp only [ports,List.flatMap_cons,List.map_append,holes_app]

def bank (w : Locked m) (s : Bool) := if s then w.left else w.right

theorem bank_unique (w : Locked m) (s : Bool) : (bank w s).Nodup := by
  cases s
  · exact (Labels.unique (w.onG.nodup m.unique_ports.2)).2.1
  · exact (Labels.unique (w.onF.nodup m.unique_ports.1)).2.1

theorem holes_perm {l r : List S} (g : holes l=holes r) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro a;rw [←holes_row,←holes_row,g]

namespace Frame
variable (F : Frame A)
theorem names (s : Bool) : ((ports F.f F.ids s).map (slot F.f)).Perm (bank w s) := by
  apply holes_perm
  rw [←port_holes,F.stock]
  cases s
  · exact A.right
  · exact A.left

theorem exact_name (g : live F.f F.ids i a) (h : live F.f F.ids i b)
    (d : slot F.f a=slot F.f b) : a=b :=
  Raw.nd_inj ((F.names i).symm.nodup (bank_unique w i)) _ (mem_ports.mpr g) _ (mem_ports.mpr h) d

theorem on_bank {s : Bool} {x : S} :
    x∈bank w s ↔ ∃ a,live F.f F.ids s a ∧ slot F.f a=x := by
  rw [←(F.names s).mem_iff,List.mem_map]
  simp only [mem_ports]
end Frame

end
end Bicolor.Phase.Original
