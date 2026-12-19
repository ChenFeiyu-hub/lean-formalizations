import Bicolor.Target
namespace Bicolor.Raw
open Routing
set_option maxHeartbeats 1300000

def NoMore (l : List K) := ∀ c r, ¬ l.Perm (used c++r)

theorem no_extra {x l r cs} (h : From x l) (p : l.Perm (cs.flatMap used++r))
    (e : Exhausted x (tally cs)) : NoMore r := by
  intro c u pe
  have pp : l.Perm ((c::cs).flatMap used++u) := by
    refine (p.trans (pe.append_left _)).trans ?_
    rw [List.flatMap_cons,←List.append_assoc]
    exact List.perm_append_comm.append_right _
  have k := coupon_fits h pp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := k
  cases c <;> simp [Exhausted,tally,List.count_cons] at * <;> omega

theorem unpack_exact {xs l i} (p : Cover EndPart xs l i) (n : NoMore l) :
    Packing l (i+2*cost xs) := by
  induction p with
  | nil => exact .nil
  | @cons a b l r t i j q _ e ih =>
    have nl : NoMore l := by
      intro c v f
      apply n c (v++r)
      rw [←List.append_assoc]
      exact e.trans (f.append_right _)
    have nr : NoMore r := by
      intro c v f
      apply n c (v++l)
      rw [←List.append_assoc]
      exact (e.trans List.perm_append_comm).trans (f.append_right _)
    specialize ih nr
    have w := q.2
    split at w
    · rename_i h
      obtain ⟨x,y,k,u⟩ := w
      rw [show i+j+2*cost (a::b)=ov x y+(j+2*cost b) by simp [cost,h];omega]
      exact .perm e.symm (.add (.path k) ih)
    · rename_i h
      obtain ⟨k,z⟩ := w
      have v : ¬ (mass l=2 ∨ mass l=4) := by
        intro bad
        obtain ⟨c,g⟩ := match_short k bad
        exact nl c [] (by simpa using g)
      rw [show i+j+2*cost (a::b)=value l+(j+2*cost b) by simp [cost,h,value,not_or.mp v];omega]
      exact .perm e.symm (.add (.ring k) ih)

theorem exact_pack {x l r cs} (h : From x l) (p : l.Perm (cs.flatMap used++r))
    (w : Wiring x (tally cs)) (e : Exhausted x (tally cs)) :
    Packing r (w.u+2*w.L) := by
  have a : Assign (r.map req) ((tally cs).pool x w.d w.e) :=
    ((Assign.ofSite _ _ _).append (Assign.ofSite _ _ _)).perm (residual h p).symm (.refl _)
  exact unpack_exact (exchange w.spliced (cap w.joined.done (contractions w.joined a.run)))
    (no_extra h p e)

theorem Split.write_exact {x l d g i} (p : Split x l d g i) (y : Completion x)
    (v : Exhausted x y.s) :
    ∃ e, Sew d e ∧ Empty e ∧ F (g+e.body) y.cost := by
  let cs := y.s.coupons
  have tc : tally cs=y.s := tally_coupons y.fits
  obtain ⟨r,q⟩ := pick_coupons p.counts (cs:=cs) (by rw [tc]; exact y.fits)
  have gen (s : Short) (w : Wiring x s) (h : tally cs=s) (v : Exhausted x s) :
      Packing r (w.u+2*w.L) := by
    subst s
    exact exact_pack p.counts q w v
  have k := gen _ y.w tc v
  obtain ⟨f,j,t,z,r1,h⟩ :=
    (Packing.perm q.symm ((coupons_pack cs).add k)).realize p.source
  have eq := record_bill p cs y tc.symm
  exact ⟨_,t,z,(p.hidden.plus r1).move rfl (by omega)⟩

theorem F.exact {g i} (p : F g i) (s : Simple g) : Minimum (Reaches g) id i := by
  have e : Reaches g = Finishes g := by
    funext j
    exact propext (reaches_iff p s)
  rw [e]
  exact p.distance s

namespace Analysis
variable {p : Problem} (a : Analysis p)
theorem write_exact (y : Completion a.cut) (v : Exhausted a.cut y.s) :
    ∃ cs, Bij p.f p.g cs ∧ Minimum (Reaches (full p.f p.g cs)) id y.cost := by
  obtain ⟨e,w,z,t⟩ := a.split.write_exact y v
  obtain ⟨cs,h,b⟩ := w.out z a.left a.right
  exact ⟨cs,h,(t.move (a.agreement b) rfl).exact (h.simple p.distinct)⟩

theorem raw_gap {cs} (v : Bij p.f p.g cs) :
    ∃ y : Completion a.cut, Minimum (Reaches (full p.f p.g cs)) id y.cost ∧
      y.cost-a.cut.value=y.s.E a.cut+(a.cut.h-y.s.h)+y.oddExtra+y.cycleExtra ∧
      (y.cost=a.cut.value ↔ y.s.E a.cut=0 ∧ y.s.h=a.cut.h ∧
        y.w.u=q a.cut.a a.cut.b (y.s.M a.cut) ∧ y.w.L=y.s.C a.cut) := by
  obtain ⟨y,t⟩ := a.read v
  exact ⟨y,t.exact (v.simple p.distinct),y.exact_gap,y.equality⟩

theorem representative :
    ∃ (y : Completion a.cut) (cs : List Edge), y.s=canonical a.cut ∧ y.cost=a.cut.value ∧
    Bij p.f p.g cs ∧ Minimum (Reaches (full p.f p.g cs)) id y.cost := by
  obtain ⟨y,c,e,h⟩ := canonical_minimizer a.cut
  obtain ⟨cs,u,v⟩ := a.write_exact y e
  exact ⟨y,cs,c,h,u,v⟩
end Analysis
end Bicolor.Raw
