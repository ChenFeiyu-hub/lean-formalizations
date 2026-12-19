import Bicolor.Batch

namespace Bicolor.Routing
open Hue
set_option maxHeartbeats 1500000
def feet (xs : List Arc) := footprints (xs.map Arc.mark)

theorem feet_append (xs ys : List Arc) :
    feet (xs++ys) = (feet xs).plus (feet ys) := by
  induction xs with
  | nil => simp [feet,footprints,Foot.zero,Foot.plus]
  | cons x xs ih =>
    simp only [feet,List.map_cons,List.cons_append,footprints] at ih ⊢
    rw [ih]
    simp [Foot.plus,Bool.or_assoc]

theorem feet_rep (n : Nat) (x : Arc) :
    feet (List.replicate n x) = if n = 0 then Foot.zero else x.mark.foot := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,show feet (x::_) = x.mark.foot.plus (feet (List.replicate n x))
      from rfl,ih]
    split <;> simp [Foot.plus,Foot.zero]

theorem feet_same (x y : Arc) (n i : Nat) (h : x.mark = y.mark) :
    feet (batch x y n i) = if n = 0 then Foot.zero else x.mark.foot := by
  simp only [batch,feet_append,feet_rep,←h]
  repeat' split
  all_goals first | omega | simp [Foot.plus,Foot.zero]

def summary (m i j n r : Int) : Foot :=
  ⟨decide (m>0 ∨ i>0 ∨ n>0),decide (m>0 ∨ j>0 ∨ r>0),
   decide (m>0),decide (n>0),decide (r>0)⟩

theorem foot_ext {s t : Foot} (hr : s.r = true ↔ t.r = true)
    (hb : s.b = true ↔ t.b = true) (hm : s.bridge = true ↔ t.bridge = true)
    (hn : s.tr = true ↔ t.tr = true) (ht : s.tb = true ↔ t.tb = true) : s = t := by
  cases s; cases t
  have e (x y : Bool) (h : x = true ↔ y = true) : x = y := by cases x <;> cases y <;> simp_all
  congr 1
  · exact e _ _ hr
  · exact e _ _ hb
  · exact e _ _ hm
  · exact e _ _ hn
  · exact e _ _ ht

theorem Site.feet_eq (f : Site) (s : Bool) (d : Pick) :
    feet (f.arcs s d) = summary f.m f.r f.b f.nR f.nB := by
  have bridge : (bridgeArc s true).mark = (bridgeArc s false).mark := rfl
  have tail (c t : Bool) : (tailArc s c t true).mark = (tailArc s c t false).mark := rfl
  simp only [arcs,feet_append,feet_rep,feet_same _ _ _ _ bridge,feet_same _ _ _ _ (tail _ _)]
  apply foot_ext
  all_goals simp [Foot.plus,summary,apply_ite (fun (x : Foot) => x.r),
    apply_ite (fun (x : Foot) => x.b),apply_ite (fun (x : Foot) => x.bridge),
    apply_ite (fun (x : Foot) => x.tr),apply_ite (fun (x : Foot) => x.tb),
    Foot.zero,Mark.foot,Arc.mark,loopArc,bridgeArc,tailArc,paint,Hue.r,Hue.b,nR,nB]
  all_goals omega

theorem feet_both (f g : Site) (d e : Pick) :
    feet (f.arcs true d ++ g.arcs false e) =
      summary (↑f.m+g.m) (↑f.r+g.r) (↑f.b+g.b) (f.nR+g.nR) (f.nB+g.nB) := by
  rw [feet_append,Site.feet_eq,Site.feet_eq]
  apply foot_ext <;> simp [Foot.plus,summary,Site.nR,Site.nB] <;> omega

theorem need_summary (m i j n r : Int) (hm : 0 ≤ m) (hn : 0 ≤ n) (hr : 0 ≤ r) :
    (summary m i j n r).need = circles m n r i j := by
  simp [summary,Foot.need,circles,island]
  repeat' split
  all_goals omega
end Bicolor.Routing
