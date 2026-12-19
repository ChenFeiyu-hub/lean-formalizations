import Phase.TotalCount

/-! A row of unused candidates on the original endpoints and the semantics of fixing one more edge. -/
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

def free (w : Locked m) (e : Edge) : Prop :=
  e.atSide true ∈ w.left ∧ e.atSide false ∈ w.right

def push (w : Locked m) (e : Edge) (g : free w e) : Locked m where
  pre := e::w.pre
  left := w.left.erase (e.atSide true)
  right := w.right.erase (e.atSide false)
  onF := w.onF.trans (((List.perm_cons_erase g.1).append_left _).trans List.perm_middle)
  onG := w.onG.trans (((List.perm_cons_erase g.2).append_left _).trans List.perm_middle)

theorem push_iff (g : free w e) :
    (push w e g).respects σ τ ↔ w.respects σ τ ∧ e∈links m σ τ := by
  constructor
  · rintro ⟨f,z,h⟩
    change (links m σ τ).Perm (e::(w.pre++z)) at h
    exact ⟨⟨f,_,h.trans List.perm_middle.symm⟩,h.mem_iff.mpr (.head _)⟩
  · rintro ⟨⟨f,z,h⟩,v⟩
    have k : e∈z := by
      rcases List.mem_append.mp (h.mem_iff.mp v) with k|k
      · have d := (Labels.unique (w.onF.nodup m.unique_ports.1)).2.2
        exact (d _ (List.mem_map.mpr ⟨_,k,rfl⟩) g.1).elim
      · exact k
    refine ⟨f,z.erase e,?_⟩
    exact h.trans (((List.perm_cons_erase k).append_left _).trans List.perm_middle)

def options (w : Locked m) (x : S) : List Edge :=
  (w.right.filter (fun y => y.c==x.c)).map (fun y => ⟨x.c,x.id,y.id⟩)

variable {a₀ : S}

theorem option_iff (x : S) (e : Edge) :
    e∈options w x ↔ e.atSide true=x ∧ e.atSide false∈w.right := by
  simp only [options,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨y,⟨d,b⟩,rfl⟩
    refine ⟨rfl,?_⟩
    change Raw.S.mk x.c y.id ∈ _
    rwa [← b]
  · rintro ⟨rfl,h⟩
    exact ⟨_,⟨h,rfl⟩,rfl⟩

theorem option_free (x : a₀∈w.left) (o : e∈options w a₀) : free w e := by
  obtain ⟨rfl,y⟩ := (option_iff _ _).mp o
  exact ⟨x,y⟩

theorem options_nd (w : Locked m) (x : S) : (options w x).Nodup := by
  have n : w.right.Nodup := bank_unique w false
  have y := List.Pairwise.filter (fun e : S => e.c==x.c) n
  have undo : ((options w x).map (fun e => e.atSide false))=
      w.right.filter (fun y => y.c==x.c) := by
    unfold options
    rw [List.map_map]
    apply List.map_congr_left (g:=id) (l:=w.right.filter (fun y => y.c==x.c)) ?_ |>.trans
    · exact List.map_id _
    · intro a h
      have d := beq_iff_eq.mp (List.mem_filter.mp h).2
      change Raw.S.mk x.c a.id = a
      rw [← d]
  have u : ((options w x).map (fun e => e.atSide false)).Nodup := undo.symm ▸ y
  unfold List.Nodup at *
  rw [List.pairwise_map] at u
  exact u.imp fun f h => f (congrArg (fun e : Edge => e.atSide false) h)

theorem row_covers (x : a₀∈w.left) (z : w.respects σ τ) :
    ∃ e,e∈options w a₀ ∧ e∈links m σ τ := by
  obtain ⟨f,z,d⟩ := z
  have k := (Raw.functions_iff _ _ _).mp f
  have v := (w.extend _).mpr ⟨(d.map _).symm.trans k.1,(d.map _).symm.trans k.2⟩
  obtain ⟨e,j,y⟩ := List.mem_map.mp (v.1.mem_iff.mpr x)
  exact ⟨e,(option_iff _ _).mpr ⟨y,v.2.mem_iff.mp (List.mem_map.mpr ⟨_,j,rfl⟩)⟩,
    d.mem_iff.mpr (List.mem_append_right _ j)⟩

theorem row_unique {x : S} {d : Edge} (g : Raw.Functions m σ τ)
    (a : e∈options w x) (b : d∈options w x) (n : e∈links m σ τ)
    (s : d∈links m σ τ) : e=d := by
  have u := ((Raw.functions_iff _ _ _).mp g).1.symm.nodup m.unique_ports.1
  exact Raw.nd_inj u _ n _ s (((option_iff _ _).mp a).1.trans ((option_iff _ _).mp b).1.symm)

end
end Bicolor.Phase.Original
