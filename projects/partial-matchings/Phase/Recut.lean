import Phase.Pointing

/-! A recurrence for labelled optimal matchings by marking one circuit and cancelling its number of possible marks. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

theorem ledger_step (n : l.Nodup) (m : h≠four) {N K : Int}
    (s : ∀z,candidate t l h z → Count (ledgerOK t (restOf l z) cs q₀ c₀) N)
    (value : rate (l.map t) h*N=K*((cs.count h:Int)+1)) :
    Count (ledgerOK t l (h::cs) q₀ c₀) K := by
  have r := (candidates n t h).dependent
    (T:=fun z => ledgerOK t (restOf l z) cs q₀ c₀) s
  have c : Count (fun b : Contact × Pointer =>
      ledgerOK t l (h::cs) q₀ c₀ b.1 ∧ trueMark t l h b.1 b.2) (rate (l.map t) h*N) := by
    apply bijective_count r
      (fun v => (join (smallPair v.1.1 v.1.2.1 v.1.2.2) v.2,v.1))
      (fun v => (v.2,cut v.1 (restOf l v.2)))
    · rintro ⟨z,p⟩ ⟨e,q⟩
      obtain ⟨w,b,f⟩ := insert e.removes n e.2.2 m q
      exact ⟨⟨w,e,b⟩,Prod.ext rfl f⟩
    · rintro ⟨p,z⟩ ⟨q,e,b⟩
      obtain ⟨w,f⟩ := peel e.removes e.2.2 m q b
      exact ⟨⟨e,w⟩,Prod.ext f rfl⟩
  exact unpoint (Q:=trueMark t l h) c (fun _ g => marked_count m g) (by omega) value

open Selection Directed
theorem fac_nonzero (r : Nat) : fac r≠0 := by
  induction r with
  | zero => decide
  | succ r ih => rw [fac];exact Int.mul_ne_zero (by omega) ih

theorem falling (x y k : Nat) : J x y k * fac k=fall x k*fall y k := by
  rw [choose_fall,choose_fall,J];ac_rfl

theorem J_step (x y k : Nat) :
    J (x+1) (y+1) (k+1)*((k:Int)+1)=((x:Int)+1)*((y:Int)+1)*J x y k := by
  apply Int.eq_of_mul_eq_mul_right (fac_nonzero k)
  rw [Int.mul_assoc,←show fac (k+1)=((k:Int)+1)*fac k by rw [fac],falling,fall,fall,Nat.add_sub_cancel,Nat.add_sub_cancel,
     Int.mul_assoc _ (J x y k),falling]
  simp only [Int.natCast_add,Int.natCast_one]
  ac_rfl

theorem J_zero (x y : Nat) : J x y 0=1 := by simp [J,choose,fac]

theorem J_times (x y k : Nat) :
    (2^(k+1)*J (x+1) (y+1) (k+1))*((k:Int)+1)=
      ((x:Int)+1)*((y:Int)+1)*2*(2^k*J x y k) := by
  rw [Int.mul_assoc,J_step,Int.pow_succ]
  ac_rfl

end Bicolor.Phase.Labels
