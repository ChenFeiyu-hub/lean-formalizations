import Bicolor.Read
import Bicolor.Ports
namespace Bicolor.Raw
open K Tip Routing Coupon
set_option maxHeartbeats 1800000

def K.side : K → Bool | bar s _ | loop s _ _ | tail s _ _ => s
def K.nt : K → Int | tail .. => 1 | _ => 0
def K.nr : K → Int | bar .. => 1 | loop _ true _ => 2 | _ => 0
def tipWt (a b c : Int) : Tip → Int
  | pin s k => if s then (if k then a else b) else -(if k then a else b)
  | free _ => c
def tileWt (a b c : Int) (k : K) := tipWt a b c k.L+tipWt a b c k.R

theorem Trail.account {l x y} (h : Trail l x y) (a b c : Int) :
    total (tileWt a b c) l=tipWt a b c x+tipWt a b c y := by
  induction h with
  | leaf | inv => simp [total,tileWt,Int.add_comm]
  | perm p _ ih => rw [←total_perm _ p,ih]
  | @cat x y s t _ _ _ _ ih jh =>
    rw [total_append,ih,jh]
    cases s <;> simp [tipWt] <;> omega

theorem Circle.balance {l} (h : Circle l) (a b c : Int) :
    total (tileWt a b c) l=0 := by
  obtain ⟨s,t,p⟩ := h
  rw [p.account]
  cases s <;> simp [tipWt] <;> omega

def zeds (k : K) : Int := if k.side then 1 else -1
theorem Circle.stats {l} (h : Circle l) :
    total zeds l=0 ∧ total (fun k => zeds k*k.nr) l=0 ∧ ∀ k ∈ l,k.nt=0 := by
  have z := h.balance 0 0 1
  have aux (xs : List K) (e : total (tileWt 0 0 1) xs=0) :
      total (tileWt 1 1 0) xs = 2*total zeds xs ∧
      total (tileWt 1 0 0) xs = total (fun k => zeds k*k.nr) xs ∧
      ∀ k ∈ xs,k.nt=0 := by
    have pos (ys : List K) : 0≤total (tileWt 0 0 1) ys := by
      induction ys with
      | nil => exact Int.le_refl _
      | cons x xs ih =>
        have k : 0≤tileWt 0 0 1 x := by cases x <;> simp [tileWt,L,R,tipWt]
        rw [total];omega
    induction xs with
    | nil => simp [total]
    | cons k ks ih =>
      have t : tileWt 0 0 1 k=k.nt ∧ 0≤k.nt := by cases k <;> simp [tileWt,L,R,tipWt,nt]
      have := pos ks
      rw [total] at e
      have zero : k.nt=0 := by omega
      obtain ⟨u,v,w⟩ := ih (by omega)
      have q : tileWt 1 1 0 k=2*zeds k ∧ tileWt 1 0 0 k=zeds k*k.nr := by
        match k with
        | bar s n => cases s <;> simp [tileWt,L,R,tipWt,nr,zeds,side]
        | loop s c n => cases s <;> cases c <;> simp [tileWt,L,R,tipWt,nr,zeds,side]
        | tail .. => simp [nt] at zero
      rw [total,total,total,total]
      exact ⟨by omega, by omega,fun a ha => by rcases List.mem_cons.mp ha with rfl|m; exact zero; exact w a m⟩
  obtain ⟨u,v,w⟩ := aux l z
  have := h.balance 1 1 0
  have := h.balance 1 0 0
  exact ⟨by omega,by omega,w⟩

def used : Coupon → List K
  | Coupon.common => [bar true 0,bar false 0]
  | redUnit => [loop true true 0,loop false true 0]
  | blueUnit => [loop true false 0,loop false false 0]
  | fTwo => [bar true 1,bar false 0]
  | gTwo => [bar true 0,bar false 1]
  | four => [bar true 0,bar true 0,bar false 0,bar false 0]
def adjust : Coupon → Int | Coupon.common => -6 | _ => -2

theorem paired_short (x y : K) (s : x.side=true) (t : y.side=false)
    (z : x.nt=0) (w : y.nt=0) (e : x.nr=y.nr) (p : x.len+y.len≤2) :
    ∃ c, [x,y]=used c := by
  match x,y with
  | bar i m,bar j n =>
    change i=true at s; change j=false at t; subst i;subst j
    simp [len] at p
    by_cases h : m=0
    · by_cases g : n=0
      · exact ⟨Coupon.common,by simp [used,h,g]⟩
      · exact ⟨gTwo,by simp [used,h,show n=1 by omega]⟩
    · exact ⟨fTwo,by simp [used,show m=1 by omega,show n=0 by omega]⟩
  | loop i a m,loop j b n =>
    change i=true at s; change j=false at t; subst i;subst j
    simp [len] at p
    have h : m=0 := by omega
    have k : n=0 := by omega
    subst m;subst n
    cases a <;> cases b <;> simp [nr] at e
    · exact ⟨blueUnit,rfl⟩
    · exact ⟨redUnit,rfl⟩
  | tail ..,_ => simp [nt] at z
  | _,tail .. => simp [nt] at w
  | bar ..,loop _ c _ | loop _ c _,bar .. => cases c <;> simp [nr] at e

theorem match_short {l : List K} (p : Circle l) (e : mass l=2 ∨ mass l=4) :
    ∃ c, l.Perm (used c) := by
  obtain ⟨b,r,h⟩ := p.stats
  have lo (a : List K) : (a.length:Int)≤mass a := by
    unfold mass
    induction a <;> simp only [List.length_cons,List.length_nil,total] <;> omega
  have v := lo l
  match l with
  | [] => simp [mass,total] at e
  | [x] => simp [total,zeds] at b; split at b <;> omega
  | [x,y] =>
    simp [total,zeds] at b r
    have u := h x (by simp)
    have t := h y (by simp)
    simp [mass,total] at e
    cases sx : x.side <;> cases sy : y.side <;> simp [sx,sy] at b r
    · obtain ⟨c,eq⟩ := paired_short y x sy sx t u (by omega) (by omega)
      exact ⟨c,eq ▸ List.Perm.swap _ _ _⟩
    · obtain ⟨c,eq⟩ := paired_short x y sx sy u t (by omega) (by omega)
      exact ⟨c,eq ▸ List.Perm.refl _⟩
  | [x,y,z] =>
    simp [total,zeds] at b
    repeat' split at b
    all_goals omega
  | [x,y,z,w] =>
    simp [mass,total] at e
    have bar0 (a : K) (ha : a ∈ [x,y,z,w]) (u : a.len=0) : a=bar a.side 0 := by
      specialize h a ha
      cases a <;> simp [nt,len,side] at *
      omega
    have i := bar0 x (by simp) (by omega)
    have j := bar0 y (by simp) (by omega)
    have k := bar0 z (by simp) (by omega)
    have n := bar0 w (by simp) (by omega)
    refine ⟨four,?_⟩
    rw [i,j,k,n]
    simp [total,zeds] at b
    cases hx : x.side <;> cases hy : y.side <;> cases hz : z.side <;> cases hw : w.side <;> simp [hx,hy,hz,hw] at b
    all_goals decide
  | x::y::z::w::t::r => simp at v; omega
end Bicolor.Raw
