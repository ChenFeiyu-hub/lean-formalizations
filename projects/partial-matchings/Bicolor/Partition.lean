import Bicolor.Shorts
namespace Bicolor.Raw
open K Tip Routing Coupon
set_option maxHeartbeats 1400000

inductive Rem : List K → Int → Int → Prop where
  | nil : Rem [] 0 0
  | path {l a b} : Trail l (free a) (free b) → Rem l (ov a b) 0
  | ring {l} : Circle l → Rem l 0 1
  | add {l r i j u v} : Rem l i j → Rem r u v → Rem (l++r) (i+u) (j+v)

theorem regroup {α} (a b c d : List α) :
    (a++b++(c++d)).Perm ((a++c)++(b++d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁:=b) (l₂:=c)).append_right d).append_left a)

theorem coupon_price (c : Coupon) : value (used c)=adjust c := by cases c <;> decide

theorem Packing.split {l i} (p : Packing l i) :
    ∃ cs r j k, l.Perm (cs.flatMap used ++r) ∧ Rem r j k ∧ i=total adjust cs+j+2*k := by
  induction p with
  | nil => exact ⟨[],[],0,0,.refl _,.nil,rfl⟩
  | path p => exact ⟨[],_,_,_,.refl _,.path p,by simp [total]⟩
  | @ring l h =>
    by_cases w : mass l=2 ∨ mass l=4
    · obtain ⟨c,e⟩ := match_short h w
      have v : value l=adjust c := by unfold value; rw [mass_perm e]; exact coupon_price c
      exact ⟨[c],[],_,_,by simpa using e,.nil,by simp [v,total]⟩
    · exact ⟨[],l,_,_,.refl _,.ring h,by simp [total,value,not_or.mp w]⟩
  | perm pe _ ih =>
    obtain ⟨cs,r,j,k,p,q,e⟩ := ih
    exact ⟨_,_,_,_,pe.symm.trans p,q,e⟩
  | add _ _ ih jh =>
    obtain ⟨cs,r,j,k,p,q,e⟩ := ih
    obtain ⟨ds,t,u,v,a,b,c⟩ := jh
    exact ⟨cs++ds,_,_,_,by rw [List.flatMap_append];exact (p.append a).trans (regroup _ _ _ _),
      q.add b,by rw [total_append];omega⟩

theorem Coupon_ring (c : Coupon) : Circle (used c) := by
  cases c with
  | common =>
    refine ⟨true,true,?_⟩
    exact Trail.cat (s:=true) (c:=false) (.leaf (bar true 0)) (.inv (bar false 0))
  | redUnit =>
    exact ⟨true,true,Trail.cat (s:=true) (c:=true) (.leaf (loop true true 0)) (.leaf (loop false true 0))⟩
  | blueUnit =>
    exact ⟨true,false,Trail.cat (s:=true) (c:=false) (.leaf (loop true false 0)) (.leaf (loop false false 0))⟩
  | fTwo =>
    exact ⟨true,true,Trail.cat (s:=true) (c:=false) (.leaf (bar true 1)) (.inv (bar false 0))⟩
  | gTwo =>
    exact ⟨true,true,Trail.cat (s:=true) (c:=false) (.leaf (bar true 0)) (.inv (bar false 1))⟩
  | four =>
    have p := Trail.cat (s:=true) (c:=false) (a:=pin true true) (b:=pin false true)
      (.leaf (bar true 0)) (.inv (bar false 0))
    exact ⟨true,true,.perm (by decide) (.cat p p)⟩

theorem coupons_pack (cs : List Coupon) : Packing (cs.flatMap used) (total adjust cs) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.flatMap_cons,total,←coupon_price]
    exact (.add (.ring (Coupon_ring c)) ih)

theorem Rem.pack {r i j} (p : Rem r i j) : ∃ d, Packing r d ∧ d ≤ i+2*j := by
  induction p with
  | nil => exact ⟨_,.nil,by decide⟩
  | path h => exact ⟨_,.path h,by omega⟩
  | ring h => exact ⟨_,.ring h,by unfold value; repeat' split; all_goals omega⟩
  | add _ _ ih jh =>
    obtain ⟨_,p,e⟩ := ih
    obtain ⟨_,q,f⟩ := jh
    exact ⟨_,.add p q,by omega⟩
end Bicolor.Raw
