import Phase.Recut

/-! The numerical recurrence agrees with H. Consume common edges first, so each of the two subsequent zero supplies is already reduced. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

open Selection
def totalWays (d : List Tile) (c : List Coupon) : Int :=
  let x := supply d true
  let y := supply d false
  J x.z y.z (c.count common)*
    (J x.w (y.z-c.count common) (c.count fTwo)*J y.w (x.z-c.count common) (c.count gTwo))*
    ((2^(c.count redUnit)*J x.r1 y.r1 (c.count redUnit))*
    (2^(c.count blueUnit)*J x.b1 y.b1 (c.count blueUnit)))

theorem ways_H (d : List Tile) (e : evenSides d) :
    totalWays d cs=H (inspect d e) (Raw.tally cs) := by
  simp only [totalWays,H,J2,inspect,Raw.tally,Int.toNat_ofNat]

theorem ways_perm {d s : List Tile} (w : d.Perm s) : totalWays d cs=totalWays s cs := by
  simp only [totalWays,supply,w.count_eq]

theorem rate_perm {d s : List Tile} (w : d.Perm s) : rate d h=rate s h := by
  rw [rate,rate,w.count_eq,w.count_eq]

theorem ways_empty (d : List Tile) : totalWays d []=1 := by
  simp [totalWays,J_zero]

def ordered (l : List Coupon) := l.Pairwise (fun a b => b=common → a=common)

theorem in_order (s : Short) : ordered s.coupons := by
  simp [ordered,Short.coupons,List.pairwise_append,List.pairwise_replicate]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro _ b h k <;> subst b <;> simp at h

theorem ways_step (d : List Tile) (m : h≠four) (r : ordered (h::cs)) :
    rate (used h++d) h*totalWays d cs=
    totalWays (used h++d) (h::cs)*((cs.count h:Int)+1) := by
  have w (e : h≠common) : cs.count common=0 := by
    rw [List.count_eq_zero]
    intro k
    exact e ((List.pairwise_cons.mp r).1 _ k rfl)
  cases h with
  | four => contradiction
  | common =>
    simp [totalWays,rate,used,Raw.used,first,second,copies,supply,List.count_cons]
    rw [show ∀a b c f : Int,a*b*c*f=(a*f)*b*c by intros;ac_rfl,J_step]
    ac_rfl
  | fTwo =>
    have n := w (by decide)
    simp [totalWays,rate,used,Raw.used,first,second,copies,supply,List.count_cons,n,J_zero]
    rw [show ∀a b c f : Int,a*b*c*f=(a*f)*b*c by intros;ac_rfl,J_step]
    ac_rfl
  | gTwo =>
    have n := w (by decide)
    simp [totalWays,rate,used,Raw.used,first,second,copies,supply,List.count_cons,n,J_zero]
    rw [show ∀a b c f : Int,a*b*c*f=a*(b*f)*c by intros;ac_rfl,J_step]
    ac_rfl
  | redUnit =>
    have n := w (by decide)
    simp [totalWays,rate,used,Raw.used,first,second,copies,supply,List.count_cons,n,J_zero]
    rw [show ∀a b c f : Int,a*(b*c)*f=a*((b*f)*c) by intros;ac_rfl,J_times]
    ac_rfl
  | blueUnit =>
    have n := w (by decide)
    simp [totalWays,rate,used,Raw.used,first,second,copies,supply,List.count_cons,n,J_zero]
    rw [show ∀a b c f : Int,a*(b*c)*f=a*(b*(c*f)) by intros;ac_rfl,J_times]
    ac_rfl

end Bicolor.Phase.Labels
