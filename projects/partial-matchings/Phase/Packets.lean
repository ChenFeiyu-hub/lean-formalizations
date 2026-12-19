import Phase.Draw

/-! The partial pair lists are canonical for their set of rows, even
when the targets are decorated with the unit-loop exchange bit. -/
namespace Bicolor.Phase.Selection
open Incidence
set_option maxHeartbeats 1600000

variable {s x y : List Nat} {k : Nat} {α : Type}
theorem one_order (h : s.Nodup) (left : x.Sublist s) (right : y.Sublist s)
    (m : ∀i,i∈x ↔ i∈y) : x=y := by
  induction s generalizing x y with
  | nil => simp at left right;rw [left,right]
  | cons a s ih =>
    obtain ⟨t,p⟩ := List.nodup_cons.mp h
    rcases List.sublist_cons_iff.mp left with u|⟨x,rfl,u⟩ <;>
      rcases List.sublist_cons_iff.mp right with v|⟨y,rfl,v⟩
    · exact ih p u v m
    · exact False.elim (t (u.subset ((m a).mpr (.head _))))
    · exact False.elim (t (v.subset ((m a).mp (.head _))))
    · apply congrArg (a::·)
      apply ih p u v
      intro i
      by_cases e : i=a
      · subst i; exact iff_of_false (fun r => t (u.subset r)) (fun r => t (v.subset r))
      · simpa [e] using m i

theorem zip_targets (p : x.Nodup) {u v : List α} (j : x.length=u.length) (w : x.length=v.length)
    (t : ∀z,z∈x.zip u ↔ z∈x.zip v) : u=v := by
  induction x generalizing u v with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero j.symm,List.eq_nil_of_length_eq_zero w.symm]
  | cons a x ih =>
    cases u with
    | nil => simp at j
    | cons b u =>
      cases v with
      | nil => simp at w
      | cons c v =>
        have h : (((a::x).zip (c::v)).map Prod.fst).Nodup := by
          rw [List.map_fst_zip (Nat.le_of_eq w)];exact p
        have r : (a,b)=(a,c) := Raw.nd_inj h _ ((t (a,b)).mp (.head _)) _ (.head _) rfl
        have e := congrArg Prod.snd r
        change b=c at e;subst c
        obtain ⟨z,p⟩ := List.nodup_cons.mp p
        apply congrArg (b::·)
        refine ih p (Nat.succ.inj j) (Nat.succ.inj w) ?_
        intro i
        by_cases e : i=(a,b)
        · have notin (l : List α) (r : x.length=l.length) : (a,b)∉x.zip l := by
            intro m;apply z
            rw [←List.map_fst_zip (Nat.le_of_eq r)];exact List.mem_map.mpr ⟨_,m,rfl⟩
          rw [e];exact iff_of_false (notin _ (Nat.succ.inj j)) (notin _ (Nat.succ.inj w))
        · simpa [e] using t i

theorem unique_table (h : s.Nodup) {u v : List α} (a : increasing s k x)
    (b : increasing s k y) (j : u.length=k) (w : v.length=k)
    (t : ∀ z,z∈x.zip u ↔ z∈y.zip v) : x=y ∧ u=v := by
  have r := a.2.trans j.symm
  have l := b.2.trans w.symm
  have m : x=y := by
    apply one_order h a.1 b.1
    intro i
    rw [←List.map_fst_zip (Nat.le_of_eq r),←List.map_fst_zip (Nat.le_of_eq l),List.mem_map,List.mem_map]
    exact exists_congr fun z => and_congr_left fun _ => t z
  subst y
  exact ⟨rfl,zip_targets (a.1.nodup h) r l t⟩

def rows (p : Packet) := p.1.zip p.2
theorem plain_unique {t : List Nat} (h : s.Nodup) {p r : Packet}
    (a : selects s t k p) (b : selects s t k r)
    (u : ∀ z,z∈rows p ↔ z∈rows r) : p=r := by
  obtain ⟨x,y⟩ := unique_table h a.1 b.1 a.2.2.2 b.2.2.2 u
  exact Prod.ext x y

abbrev Signed := Packet × Board.Word
def signed (s t : List Nat) (k : Nat) (p : Signed) :=
  selects s t k p.1 ∧ p.2.length=k
def coloured (p : Signed) := p.1.1.zip (p.1.2.zip p.2)

theorem signed_unique {t : List Nat} (h : s.Nodup) {p r : Signed}
    (a : signed s t k p) (b : signed s t k r)
    (u : ∀ z,z∈coloured p ↔ z∈coloured r) : p=r := by
  have i := a.1.2.2.2.trans a.2.symm
  have j := b.1.2.2.2.trans b.2.symm
  have l : (p.1.2.zip p.2).length=k := by simp [i,a.2]
  have m : (r.1.2.zip r.2).length=k := by simp [j,b.2]
  obtain ⟨x,y⟩ := unique_table h a.1.1 b.1.1 l m u
  have z := congrArg (List.map Prod.fst) y
  have w := congrArg (List.map Prod.snd) y
  rw [List.map_fst_zip (Nat.le_of_eq i),List.map_fst_zip (Nat.le_of_eq j)] at z
  rw [List.map_snd_zip (Nat.le_of_eq i.symm),List.map_snd_zip (Nat.le_of_eq j.symm)] at w
  exact Prod.ext (Prod.ext x z) w

theorem bits (k : Nat) : Count (fun v : Board.Word => v.length=k) ((2:Int)^k) := by
  have size : ((Board.words k).length:Int)=(2:Int)^k := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [Board.words,List.length_append,List.length_map,List.length_map,Int.natCast_add,ih,
        Int.pow_succ]; omega
  exact ⟨_,Board.all_words _,size⟩

theorem signed_count {t : List Nat} (u : s.Nodup) (v : t.Nodup) (k : Nat) :
    Count (signed s t k) ((2:Int)^k*J s.length t.length k) := by
  rw [Int.mul_comm]
  exact (partial_count u v k).times (bits k)

end Bicolor.Phase.Selection
