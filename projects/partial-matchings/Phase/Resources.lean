import Phase.Book

/-! Exact capacities in the full residual table. The same conclusion holds
for each disjoint concrete choice giving the specified six counts. -/
namespace Bicolor.Phase
open Routing Tile
open Raw (fours tally)
set_option maxHeartbeats 2000000

variable {l r : List Tile} {cs : List Coupon} {s : Short}

theorem out_plain (cs : List Coupon) :
    takeOut cs = (cs.flatMap Raw.used).map plain := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold takeOut at *
    simp only [List.flatMap_cons,List.map_append,used,ih]

theorem stock_counts (cs : List Coupon) (b : Bool) :
    let s := tally cs
    let f := supply (takeOut cs) b
    (f.z:Int)=s.k+2*s.p+(if b then s.g2 else s.f2) ∧
    (f.w:Int)=(if b then s.f2 else s.g2) ∧ (f.r1:Int)=s.hr ∧ (f.b1:Int)=s.hb := by
  have map_count (k : Raw.K) (u : List Raw.K) :
      (u.map plain).count (plain k)=u.count k := by
    induction u <;> simp [List.count_cons, *]
  simp only [supply,out_plain,map_count]
  obtain ⟨u,v,w,z,_⟩ := Raw.count_used cs b
  exact ⟨u,v,w,z⟩

theorem available (h : evenSides l) (p : l.Perm (takeOut cs++r)) :
    Holds (inspect l h) (tally cs) := by
  have e (k : Tile) : (takeOut cs).count k ≤ l.count k := by
    rw [p.count_eq,List.count_append];omega
  have both (b : Bool) := And.intro (e (plain (.bar b 0)))
    (And.intro (e (plain (.bar b 1)))
      (And.intro (e (plain (.loop b true 0))) (e (plain (.loop b false 0)))))
  have u := stock_counts cs true
  have v := stock_counts cs false
  have f := both true
  have g := both false
  simp only [supply,tally,if_true,if_false,Bool.false_eq_true] at u v
  constructor <;> simp only [inspect,supply,tally] <;> omega

theorem will_fit {x : Book} (h : Holds x s) : tally s.coupons=s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  simp [Short.coupons,tally,List.count_replicate]
  congr 1 <;> omega

theorem pick {h : evenSides l} (p : Holds (inspect l h) (tally cs)) :
    ∃ r, l.Perm (takeOut cs++r) := by
  have k (a : Tile) (e : ∀ c, a ∉ used c) : (takeOut cs).count a=0 := by
    apply List.count_eq_zero_of_not_mem
    intro w
    obtain ⟨c,_,q⟩ := List.mem_flatMap.mp w
    exact e c q
  obtain ⟨_,_,_,_,_,_,rf,rg,bf,bg,wf,wg,zf,zg⟩ := p
  simp only [inspect,supply] at *
  apply Raw.subtract_list
  intro a
  match a with
  | plain (.bar s 0) | plain (.bar s 1) | plain (.loop s true 0) | plain (.loop s false 0) =>
    have := stock_counts cs s
    cases s <;> simp only [supply,if_true,if_false,Bool.false_eq_true] at this <;> omega
  | plain (.bar _ (_+2)) | plain (.loop _ _ (_+1)) | plain (.tail ..) | skew .. | across .. =>
    rw [k _ (by intro c;cases c <;>simp [used,Raw.used])]
    omega

theorem used_balanced (cs : List Coupon) (c : Bool) :
    quota (takeOut cs) true c=quota (takeOut cs) false c := by
  unfold takeOut quota
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [List.flatMap_cons,total_append,total_append,ih]
    cases c <;> cases a <;> rfl

theorem used_totals (cs : List Coupon) :
    let l := takeOut cs
    let s := tally cs
    bridges l=2*s.k+2*s.j+4*s.p ∧ loops l true=2*s.hr ∧ loops l false=2*s.hb ∧
      tips l true=0 ∧ tips l false=0 ∧ delta l true=0 ∧ delta l false=0 := by
  simp only [takeOut,tally,Short.j,bridges,loops,tips,delta]
  induction cs with
  | nil => decide
  | cons c cs ih =>
    cases c <;>
      simp [List.count_cons,used,Raw.used,total,isBridge,fragment,endpoint,
        Tile.L,Tile.R,Raw.K.L,Raw.K.R,Many.bridge,colorLoop,endsHere,excess,Many.tailDiff] at * <;> omega

theorem after_pick (h : evenSides l) (p : l.Perm (takeOut cs++r)) :
    evenSides r ∧ oddMin r=(inspect l h).Q (tally cs) ∧
      closedCount r=(inspect l h).C (tally cs) := by
  have e (f : Tile → Int) : total f l=total f (takeOut cs)+total f r := by
    rw [total_perm _ p,total_append]
  have a := used_totals cs
  refine ⟨?_,?_⟩
  · intro c
    have g := h c
    have v := used_balanced cs c
    unfold quota at *
    rw [e,e,v] at g
    omega
  obtain ⟨u,v,w,q,z,t,f⟩ := a
  simp only [bridges,loops,tips,delta] at u v w q z t f
  simp only [oddMin,closedCount,Book.Q,Book.M,Book.I,Book.J,Book.C,inspect,
    bridges,loops,tips,delta,e,u,v,w,q,z,t,f,Int.zero_add]
  have val := e isBridge
  have eq : 2*(tally cs).k+2*(tally cs).j+4*(tally cs).p+total isBridge r-
      2*(tally cs).k-2*(tally cs).j-4*(tally cs).p=total isBridge r := by omega
  rw [eq,show 2*(tally cs).hr+total (colorLoop true) r-2*(tally cs).hr=total (colorLoop true) r by omega,
    show 2*(tally cs).hb+total (colorLoop false) r-2*(tally cs).hb=total (colorLoop false) r by omega]
  exact ⟨rfl,rfl⟩

end Bicolor.Phase
