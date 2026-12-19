import Phase.Isolate

/-! The determinant product counts all perfect contacts on the original names remaining after a choice of small cycles. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}

def localGoal (t : Nat → Tile) (l : List Nat) (d : List Tile) :=
  meets t l (oddMin d) (Board.rings (anchor d))

def residual (t : Nat → Tile) (l : List Nat) (d : List Tile) :=
  meets t l (oddMin d) (closedCount d)

theorem local_count {d : List Tile} (n : l.Nodup) (m : l.map t=d)
    {b : Codes} (e : (board d).complete b) :
    ∃ k,Count (localGoal t l d) k ∧
      Incidence.value d b=k*2^((oddMin d).toNat+Board.rings (anchor d)) := by
  obtain ⟨k,x,y⟩ := counted d e
  exact ⟨_,same_count (board d).unique n (by rw [m,recover]) x,y⟩

theorem residual_both {d : List Tile} (n : (l++r).Nodup) (e : evenSides d)
    (a : l.map t=(parts d).1) (b : r.map t=(parts d).2) {j k : Int}
    (x : Count (localGoal t l (parts d).1) j) (y : Count (localGoal t r (parts d).2) k) :
    Count (residual t (l++r) d) (j*k) := by
  obtain ⟨q,c⟩ := side_sums e
  refine bijective_count (x.times y) (fun v => join v.1 v.2) (fun p => (cut p l,cut p r)) ?_ ?_
  · rintro ⟨p,g⟩ ⟨⟨w,u,h,z,m⟩,⟨v,j,y,i,r₀⟩⟩
    have L : small p (join p g) l := fun _ _ _ s => .inl s
    have R : small g (join p g) r := fun _ _ _ s => .inr s
    exact ⟨⟨w.union v n,_,(h.mono L).add (y.mono R),by rw [Score.add_u,z,i,q],
      by rw [rings_add,m,r₀,c]⟩,Prod.ext (combine_left w v n) (combine_right w v n)⟩
  · rintro p ⟨w,u,h,z,m⟩
    have r := parts_inside w a b
    obtain ⟨f,g,v⟩ := w.split r
    obtain ⟨x,y,j,k,rfl⟩ := h.divide w r
    obtain ⟨i,o⟩ := j.lower f a
    obtain ⟨a₁,b₁⟩ := k.lower g b
    rw [Score.add_u] at z
    rw [rings_add] at m
    exact ⟨⟨⟨f,_,j,by omega,by omega⟩,⟨g,_,k,by omega,by omega⟩⟩,v⟩

theorem residual_count {d : List Tile} (n : l.Nodup) (e : evenSides d) (a : (l.map t).Perm d)
    {b g : Codes} (m : indexed d b g) :
    ∃ k,Count (residual t l d) k ∧
      Incidence.value (parts d).1 b*Incidence.value (parts d).2 g=
        k*2^((oddMin d).toNat+(closedCount d).toNat) := by
  obtain ⟨r,s,h,f,z⟩ := separate (a.trans (partition d))
  have w := h.nodup n
  obtain ⟨i,p,u⟩ := local_count (unique w).1 f m.1
  obtain ⟨j,q,v⟩ := local_count (unique w).2.1 z m.2
  have c := residual_both w e f z p q
  refine ⟨_,same_count w n (h.symm.map t) c,?_⟩
  have k : ((oddMin d).toNat+(closedCount d).toNat)=
      (oddMin (parts d).1).toNat+Board.rings (anchor (parts d).1)+
        ((oddMin (parts d).2).toNat+Board.rings (anchor (parts d).2)) := by
    have := q_sum e;have := c_sum d;omega
  rw [u,v,k]
  conv => rhs;rw [powers]
  ac_rfl

end Bicolor.Phase.Labels
