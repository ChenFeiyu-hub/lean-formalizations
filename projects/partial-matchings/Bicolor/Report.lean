import Bicolor.RawLists
import Bicolor.Spectra
import Bicolor.Transfer
namespace Bicolor.Raw
open Edits Routing Tip
set_option maxHeartbeats 1600000

/-- C 0 represents a common edge with one copy in each color. -/
def tiny : Part → Int
  | .C 0 => 1
  | _ => 0

theorem Shape.volume {l a d} (p : Shape l a) (s : Source l d) :
    3*(xorSize a+2*total tiny a)=d.w := by
  induction p generalizing d with
  | nil => rw [s.empty rfl]; rfl
  | @line l u v n tr e _ =>
    obtain ⟨t,h,x,y,m,g,_,_,_,_,rfl⟩ := tr.realize s
    rw [h.weight]
    simp [xorSize,total,edges,tiny,tag,solid]
    omega
  | @cycle l k tr e =>
    obtain ⟨side,c,p⟩ := tr
    obtain ⟨t,h,x,y,m,g,_,_,_,_,rfl⟩ := p.realize s
    rw [h.weight]
    cases side <;> cases k <;> simp [xorSize,total,edges,tiny,tag,post,solid] <;> omega
  | plus _ _ ih jh =>
    obtain ⟨_,_,rfl,u,v⟩ := s.split
    specialize ih u
    specialize jh v
    unfold xorSize at *
    rw [total_append,total_append,dw];omega
  | perm pe _ ih => exact ih (s.perm pe.symm)

def fours (s : Short) := s.h+s.j+s.p

theorem add_tally (cs ds : List Coupon) :
    (tally (cs++ds)).k=(tally cs).k+(tally ds).k ∧
    fours (tally (cs++ds))=fours (tally cs)+fours (tally ds) := by
  simp [tally,fours,Short.h,Short.j,List.count_append];omega

theorem Shape.report {l a} (p : Shape l a) :
    ∃ cs r, l.Perm (cs.flatMap used ++ r) ∧ Rem r (total oddP a) (total big a) ∧
    total tiny a=(tally cs).k ∧ total square a=fours (tally cs) := by
  induction p with
  | nil => exact ⟨[],[],.refl _,.nil,rfl,rfl⟩
  | line tr _ z =>
    refine ⟨[],_,.refl _,?_,rfl,rfl⟩
    simp [total,oddP,big,z]
    exact .path tr
  | @cycle l k h e =>
    match k with
    | 0 | 1 =>
      obtain ⟨c,pe⟩ := match_short h (by omega)
      have z := (mass_perm pe).symm.trans e
      refine ⟨[c],[],by simpa using pe,.nil,?_⟩
      cases c <;> first | decide | contradiction | (revert z;decide)
    | _+2 => exact ⟨[],l,.refl _,.ring h,rfl,rfl⟩
  | perm pe _ ih =>
    obtain ⟨cs,r,q,z⟩ := ih
    exact ⟨_,_,pe.symm.trans q,z⟩
  | plus _ _ ih jh =>
    obtain ⟨cs,r,p,u,v,w⟩ := ih
    obtain ⟨ds,t,q,i,j,k⟩ := jh
    refine ⟨cs++ds,_,by rw [List.flatMap_append];exact (p.append q).trans (regroup _ _ _ _),?_⟩
    simp only [total_append,(add_tally cs ds).1,(add_tally cs ds).2,v,w,j,k]
    exact ⟨u.add i,trivial,trivial⟩

/-- The color of the socket at either end of a fragment. -/
def socketColor : Tip → Bool
  | pin _ c => c
  | free c => !c

theorem Trail.length_info {l a b} (p : Trail l a b) :
    1 ≤ mass l ∧ mass l % 2 = (if socketColor a=socketColor b then 0 else 1) := by
  induction p with
  | leaf k | inv k =>
    cases k with
    | bar | loop => simp [mass,total,K.len,K.L,K.R,socketColor] <;> omega
    | tail _ c n =>
      cases c <;> by_cases h : n%2=0 <;>
        simp [mass,total,K.len,K.L,K.R,socketColor,shade,h] <;> omega
  | perm pe _ ih => rw [←mass_perm pe];exact ih
  | @cat a b s c l r _ _ ih jh =>
    rw [mass_cat]
    constructor
    · omega
    · rw [Int.add_emod,ih.2,jh.2]
      cases socketColor a <;> cases socketColor b <;> cases c <;> cases s <;> decide

theorem unpack_shape {xs l i} (p : Cover EndPart xs l i) (n : NoMore l) :
    ∃ a, Shape l a ∧ total tiny a=0 ∧ total square a=0 ∧
      total oddP a=i ∧ total big a=cost xs := by
  induction p with
  | nil => exact ⟨_,.nil,rfl,rfl,rfl,rfl⟩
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
    obtain ⟨a',f,g,h,u,v⟩ := ih nr
    have w := q.2
    split at w
    · rename_i isLine
      obtain ⟨x,y,k,hk⟩ := w
      let m := (mass l-1).toNat
      have t := k.length_info
      have z : (m:Int)%2=ov x y := by
        unfold m ov
        cases x <;> cases y <;> simp [socketColor] at t ⊢ <;> omega
      refine ⟨_,.perm e.symm (.plus (.line k (n:=m) (by unfold m;omega) z) f),?_⟩
      simp [total,oddP,big,square,tiny,cost,isLine,z,g,h,u,v];omega
    · rename_i isCircle
      obtain ⟨k,hk⟩ := w
      have bad : ¬ (mass l=2 ∨ mass l=4) := by
        intro z
        obtain ⟨c,t⟩ := match_short k z
        exact nl c [] (by simpa using t)
      have t : 1 ≤ mass l ∧ mass l%2=0 := by
        obtain ⟨s,c,y⟩ := k
        simpa [socketColor] using y.length_info
      let m := ((mass l-6)/2).toNat
      have z : mass l=2*((m+2:Nat):Int)+2 := by unfold m; omega
      refine ⟨_,.perm e.symm (.plus (.cycle k z) f),?_⟩
      simp [total,oddP,big,square,tiny,cost,isCircle,g,h,u,v];omega

theorem coupon_component (c : Coupon) :
    ∃ k : Nat, mass (used c)=2*(k:Int)+2 ∧
      tiny (.C k)=(tally [c]).k ∧ square (.C k)=fours (tally [c]) ∧ big (.C k)=0 := by
  cases c <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩

theorem coupons_shape (cs : List Coupon) :
    ∃ a, Shape (cs.flatMap used) a ∧ total tiny a=(tally cs).k ∧
      total square a=fours (tally cs) ∧ total oddP a=0 ∧ total big a=0 := by
  induction cs with
  | nil => exact ⟨_,.nil,rfl,rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨a,p,u,v,w,z⟩ := ih
    obtain ⟨k,e,i,j,b⟩ := coupon_component c
    rw [List.flatMap_cons]
    refine ⟨_,.plus (.cycle (Coupon_ring c) e) p,?_⟩
    have := add_tally [c] cs
    simp only [List.singleton_append] at this
    simp [total,u,v,w,z,i,j,b,oddP,this.1,this.2]

/-- Statistics of the newly formed components alone. -/
structure Stats {x : Cut} (y : Completion x) (a : State) : Prop where
  pair : total tiny a=y.s.k
  quad : total square a=fours y.s
  odd : total oddP a=y.w.u
  long : total big a=y.w.L

theorem project_shape {l a x} (h : From x l) (p : Shape l a) :
    ∃ y : Completion x, Stats y a := by
  obtain ⟨cs,r,q,z,u,v⟩ := p.report
  obtain ⟨w,i,j⟩ := z.project h q
  exact ⟨⟨_,coupon_fits h q,w⟩,u,v,i.symm,j.symm⟩

theorem residual_spectrum {x l r cs} (h : From x l) (p : l.Perm (cs.flatMap used++r))
    {s} (w : Wiring x s) (e : tally cs=s) (v : Exhausted x s) :
    ∃ a, Shape r a ∧ total tiny a=0 ∧ total square a=0 ∧
      total oddP a=w.u ∧ total big a=w.L := by
  subst s
  have a : Assign (r.map req) ((tally cs).pool x w.d w.e) :=
    ((Assign.ofSite _ _ _).append (Assign.ofSite _ _ _)).perm (residual h p).symm (.refl _)
  exact unpack_shape (exchange w.spliced (cap w.joined.done (contractions w.joined a.run)))
    (no_extra h p v)

theorem shape_of_exhausted {x l} (h : From x l) (y : Completion x)
    (v : Exhausted x y.s) : ∃ a, Shape l a ∧ Stats y a := by
  let cs := y.s.coupons
  have tc : tally cs=y.s := tally_coupons y.fits
  obtain ⟨r,q⟩ := pick_coupons h (cs:=cs) (by rw [tc]; exact y.fits)
  obtain ⟨a,r1,r2,r3,r4,r5⟩ := residual_spectrum h q y.w tc v
  obtain ⟨b,p,p2,p3,p4,p5⟩ := coupons_shape cs
  refine ⟨_,.perm q.symm (p.plus r1),?_⟩
  constructor <;> simp [total_append,p2,p3,p4,p5,r2,r3,r4,r5,tc]

end Bicolor.Raw
