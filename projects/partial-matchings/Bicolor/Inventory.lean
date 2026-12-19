import Bicolor.Partition
namespace Bicolor.Raw
open K Routing
set_option maxHeartbeats 2200000

inductive Mode | B | L (c : Bool) | T (c t : Bool)
  deriving Repr,DecidableEq
open Mode
abbrev M := Bool × Mode
local instance (priority := 1200) : BEq M := instBEqOfDecidableEq
def req : K → M
  | bar s _ => (s,B)
  | loop s c _ => (s,L c)
  | tail s c n => (s,T c (shade c n))
def need (l : List K) (s : Bool) (m : Mode) : Nat := (l.map req).count (s,m)

def sideFace (l : List K) (s : Bool) : Face :=
  ⟨l.count (bar s 0),l.count (bar s 1),
    need l s B-l.count (bar s 0)-l.count (bar s 1),
    l.count (loop s true 0),need l s (L true)-l.count (loop s true 0),
    l.count (loop s false 0),need l s (L false)-l.count (loop s false 0),
    need l s (T true true),need l s (T true false),
    need l s (T false true),need l s (T false false)⟩

theorem resources (l : List K) (s : Bool) :
    l.count (bar s 0)+l.count (bar s 1) ≤ need l s B ∧
    l.count (loop s true 0) ≤ need l s (L true) ∧
    l.count (loop s false 0) ≤ need l s (L false) := by
  unfold need
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a with
    | bar w n =>
      by_cases e : w=s
      · subst w; simp [req,List.count_cons]; by_cases h : n=0 <;> by_cases u : n=1 <;> simp [h,u] <;> omega
      · simp [req,List.count_cons,e,ih]
    | loop w c n =>
      by_cases e : w=s
      · subst w; cases c <;> simp [req,List.count_cons] <;> repeat' split
        all_goals omega
      · simp [req,List.count_cons,e,ih]
    | tail => simp [req,List.count_cons,ih]

theorem sizes (l : List K) (s : Bool) :
    (sideFace l s).m=need l s B ∧
    (sideFace l s).lR=need l s (L true) ∧ (sideFace l s).lB=need l s (L false) := by
  have := resources l s
  simp only [Face.m,Face.lR,Face.lB,sideFace]
  omega

def From (x : Cut) (l : List K) := x.f=sideFace l true ∧ x.g=sideFace l false
def request (f : Site) (s : Bool) :=
  List.replicate f.r (s,L true) ++ List.replicate f.b (s,L false) ++
  List.replicate f.m (s,B) ++ List.replicate f.rr (s,T true true) ++
  List.replicate f.rb (s,T true false) ++ List.replicate f.br (s,T false true) ++
  List.replicate f.bb (s,T false false)

def tally (cs : List Coupon) : Short :=
  ⟨cs.count .common,cs.count .redUnit,cs.count .blueUnit,
    cs.count .fTwo,cs.count .gTwo,cs.count .four⟩

theorem count_used (cs : List Coupon) (b : Bool) :
    let s := tally cs
    let l := cs.flatMap used
    (l.count (bar b 0):Int) = s.k+2*s.p+(if b then s.g2 else s.f2) ∧
    (l.count (bar b 1):Int) = (if b then s.f2 else s.g2) ∧
    (l.count (loop b true 0):Int)=s.hr ∧ (l.count (loop b false 0):Int)=s.hb ∧
    (need l b B:Int)=s.k+2*s.p+s.j ∧ (need l b (L true):Int)=s.hr ∧
    (need l b (L false):Int)=s.hb := by
  simp only [tally,Short.j,need]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    cases c <;> cases b <;>
      simp [List.count_cons,used,req] at * <;> omega

theorem count_used_tail (cs : List Coupon) (b c t : Bool) :
    need (cs.flatMap used) b (T c t)=0 := by
  unfold need
  induction cs with
  | nil => rfl
  | cons a cs ih => cases a <;> simp [used,req,List.count_cons,ih]

theorem bill_used (cs : List Coupon) : total adjust cs =
    -6*(tally cs).k-2*((tally cs).h+(tally cs).j+(tally cs).p) := by
  simp only [Short.h,Short.j,tally]
  induction cs with
  | nil => rfl
  | cons a cs ih => cases a <;> simp [total,List.count_cons,adjust] <;> omega

variable {l r : List K} {x : Cut} {cs : List Coupon}
theorem coupon_fits (f : From x l) (p : l.Perm (cs.flatMap used++r)) : Fits x (tally cs) := by
  have sub (k : K) : (cs.flatMap used).count k ≤ l.count k := by
    rw [p.count_eq,List.count_append];omega
  have h := count_used cs true
  have w := count_used cs false
  have all (s : Bool) := And.intro (sub (bar s 0))
    (And.intro (sub (bar s 1)) (And.intro (sub (loop s true 0)) (sub (loop s false 0))))
  have a := all true
  have b := all false
  simp only [tally,if_true,Bool.false_eq_true,if_false] at h w
  constructor <;> simp only [f.1,f.2,sideFace,tally] <;> omega

theorem residual (f : From x l) (p : l.Perm (cs.flatMap used++r)) :
    let s := tally cs
    (r.map req).Perm (request (s.left x) true ++ request (s.right x) false) := by
  have eq (s : Bool) (m : Mode) :
      need l s m = need (cs.flatMap used) s m+need r s m := by
    unfold need
    have z := (p.map req).count_eq (s,m)
    rw [List.map_append,List.count_append] at z
    exact z
  have a := count_used cs true
  have b := count_used cs false
  have sf := sizes l true
  have sg := sizes l false
  have main (s : Bool) := And.intro (eq s B) (And.intro (eq s (L true)) (eq s (L false)))
  have i := main true
  have j := main false
  have te (s c t : Bool) : need l s (T c t)=need r s (T c t) := by
    rw [eq,count_used_tail,Nat.zero_add]
  have ff : (tally cs).left x =
      ⟨need r true (L true),need r true (L false),need r true B,need r true (T true true),
       need r true (T true false),need r true (T false true),need r true (T false false)⟩ := by
    simp only [Short.left,Short.Rf,Short.Lf,Short.Bf,f.1]
    congr 1 <;> first | exact te _ _ _ | omega
  have gg : (tally cs).right x =
      ⟨need r false (L true),need r false (L false),need r false B,need r false (T true true),
       need r false (T true false),need r false (T false true),need r false (T false false)⟩ := by
    simp only [Short.right,Short.Rg,Short.Lg,Short.Bg,f.2]
    congr 1 <;> first | exact te _ _ _ | omega
  simp only [ff,gg]
  apply List.perm_iff_count.mpr
  rintro ⟨s,m⟩
  cases s <;> cases m with
  | B => simp [request,List.count_replicate,need] <;> rfl
  | L c => cases c <;> simp [request,List.count_replicate,need] <;> rfl
  | T c t => cases c <;> cases t <;> simp [request,List.count_replicate,need] <;> rfl

theorem tally_coupons {s : Short} (h : Fits x s) : tally s.coupons=s := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  simp [Short.coupons,tally,List.count_replicate]
  congr 1 <;> omega

theorem subtract_list {α : Type} [DecidableEq α] (l r : List α)
    (h : ∀ k, l.count k ≤ r.count k) : ∃ u,r.Perm (l++u) := by
  induction l generalizing r with
  | nil => exact ⟨r,.refl _⟩
  | cons a l ih =>
    have m : a∈r := List.count_pos_iff.mp (by have := h a; simp at this; omega)
    have p := List.perm_cons_erase m
    obtain ⟨u,q⟩ := ih (r.erase a) (by
      intro k
      specialize h k
      rw [p.count_eq,List.count_cons,List.count_cons] at h
      omega)
    exact ⟨_,p.trans (q.cons _)⟩

theorem pick_coupons (f : From x l) (h : Fits x (tally cs)) :
    ∃ r, l.Perm (cs.flatMap used++r) := by
  have k (a : K) (e : ∀ c, a ∉ used c) : (cs.flatMap used).count a=0 := by
    apply List.count_eq_zero_of_not_mem
    intro w
    obtain ⟨c,_,q⟩ := List.mem_flatMap.mp w
    exact e c q
  obtain ⟨_,_,_,_,_,_,rf,rg,bf,bg,wf,wg,zf,zg⟩ := h
  simp only [f.1,f.2,sideFace] at *
  apply subtract_list
  intro a
  match a with
  | bar s 0 | bar s 1 | loop s true 0 | loop s false 0 =>
    have := count_used cs s
    cases s <;> simp only [if_true,if_false,Bool.false_eq_true] at this <;> omega
  | bar _ (_+2) | loop _ _ (_+1) | tail .. =>
    rw [k _ (by intro c; cases c <;> simp [used])]
    omega
end Bicolor.Raw
