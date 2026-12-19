import Phase.Tariff

/-! Induction over all actual short choices. It counts matchings on arbitrary distinct names, without any marking, orientation, or witness in the final set. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

variable {d z₀ : List Tile}

theorem leftover {b : Pointer} (e : candidate t l h b) (m : h≠four) :
    (l.map t).Perm (used h++(restOf l b).map t) := by
  have g := e.removes.map t
  rwa [List.map_append,List.map_cons,List.map_cons,List.map_nil,
    e.2.2.1,e.2.2.2.1,←both_kinds m] at g

theorem peel_all {N : Int} (n : l.Nodup) (w : (l.map t).Perm (takeOut cs++d))
    (z : four∉cs) (o : ordered cs)
    (base : ∀ r : List Nat,r.Nodup → (r.map t).Perm d → Count (ledgerOK t r [] q₀ c₀) N) :
    Count (ledgerOK t l cs q₀ c₀) (totalWays (l.map t) cs*N) := by
  induction cs generalizing l with
  | nil =>
    rw [ways_empty,Int.one_mul]
    exact base l n w
  | cons h cs ih =>
    have m : h≠four := by intro u;subst h;exact z (.head _)
    have a : (l.map t).Perm (used h++(takeOut cs++d)) := by
      simpa only [takeOut,List.flatMap_cons,List.append_assoc] using w
    apply ledger_step n m (N:=totalWays (takeOut cs++d) cs*N)
    · intro b e
      have p := leftover e m
      have v := (List.perm_append_left_iff _).mp (p.symm.trans a)
      have k := ih (unique (e.removes.nodup n)).2.1 v (fun t => z (.tail _ t))
        (List.pairwise_cons.mp o).2
      rw [ways_perm v] at k
      exact k
    · rw [ways_perm a,rate_perm a,←Int.mul_assoc,ways_step _ m o]
      ac_rfl

theorem clean_aggregate {e : evenSides d} (m : regular d)
    (h : Listed (inspect d e) (Raw.tally cs)) (g : d.Perm (takeOut cs++z₀))
    (b : ordered cs) (n : l.Nodup) (a : (l.map t).Perm d)
    {f v : Codes} (z : indexed z₀ f v) :
    ∃ i, Count (paid t l ((inspect d e).result (Raw.tally cs))) i ∧
      i*weights (inspect d e) (Raw.tally cs)=
        Selection.H (inspect d e) (Raw.tally cs)*Incidence.value (parts z₀).1 f*Incidence.value (parts z₀).2 v := by
  obtain ⟨ee,q,c⟩ := after_pick e g
  have v₀ := (Selection.listed h).1
  have j : four∉cs := List.count_eq_zero.mp (by unfold Raw.tally at v₀;simp at v₀;omega)
  obtain ⟨A,B,X,Y,Z⟩ := separate (a.trans g)
  have k := (unique (X.nodup n)).2.1
  obtain ⟨N,F,Q⟩ := residual_count (t:=t) k ee (by rw [Z]) z
  have init (r : List Nat) (m₀ : r.Nodup) (v₁ : (r.map t).Perm z₀) :
      Count (ledgerOK t r [] (oddMin z₀) (closedCount z₀)) N := by
    exact (same_count k m₀ (show (B.map t).Perm (r.map t) by rw [Z];exact v₁.symm) F).congr
      (fun _ => empty_ledger m v₁ g h)
  have L := peel_all n (a.trans g) j b init
  rw [ways_perm a,ways_H d e,q,c] at L
  refine ⟨_,L.congr ?_,?_⟩
  · intro p
    have v := ledger_iff (p:=p) m a h
    have v₂ := tally_equiv (will_fit h.resources.1)
    have j₀ : shortList (Raw.tally cs).coupons=shortList cs := by unfold shortList;rw [will_fit h.resources.1]
    rw [v]
    simp only [ledgerOK,census,j₀,v₂.count_eq]
  · rw [weights,←q,←c,Int.mul_assoc,←Q];ac_rfl

end Bicolor.Phase.Labels
