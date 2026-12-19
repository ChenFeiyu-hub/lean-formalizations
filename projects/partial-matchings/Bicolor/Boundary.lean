import Bicolor.Trail
namespace Bicolor.Raw
open Routing Tip
set_option maxHeartbeats 1400000

structure D where
  body : G
  ports : Bool → G
  w : Int
instance : Add D := ⟨fun a b => ⟨a.body+b.body,fun s => a.ports s+b.ports s,a.w+b.w⟩⟩
instance : Zero D := ⟨⟨0,fun _=>0,0⟩⟩
@[simp] theorem db (a b : D) : (a+b).body=a.body+b.body := rfl
@[simp] theorem dp (a b : D) (s) : (a+b).ports s=a.ports s+b.ports s := rfl
@[simp] theorem dw (a b : D) : (a+b).w=a.w+b.w := rfl
@[simp] theorem zb : (0:D).body=0 := rfl
@[simp] theorem zp (s) : (0:D).ports s=0 := rfl
@[simp] theorem zw : (0:D).w=0 := rfl
theorem dex {a b : D} (u : a.body=b.body) (v : ∀ s,a.ports s=b.ports s) (w : a.w=b.w) : a=b := by
  cases a; cases b; congr 1
  exact funext v
instance : Std.Associative (α:=D) (· + ·) :=
  ⟨fun _ _ _ => by apply dex <;> intros <;> simp [ga,Int.add_assoc]⟩
instance : Std.Commutative (α:=D) (· + ·) :=
  ⟨fun _ _ => by apply dex <;> intros <;> simp [gc,Int.add_comm]⟩
@[simp] theorem d0 (a : D) : a+0=a := by apply dex <;> intros <;> simp
@[simp] theorem zd (a : D) : 0+a=a := by apply dex <;> intros <;> simp
theorem da (a b c : D) : a+b+c=a+(b+c) := by ac_rfl
theorem dc (a b : D) : a+b=b+a := by ac_rfl
theorem dcancel {a b c : D} (h : a+b=a+c) : b=c := by
  apply dex
  · exact cancel (congrArg D.body h : a.body+b.body=a.body+c.body)
  · intro s
    exact cancel (congrArg (fun d => d.ports s) h : a.ports s+b.ports s=a.ports s+c.ports s)
  · exact Int.add_left_cancel (congrArg D.w h : a.w+b.w=a.w+c.w)
noncomputable def solid (g : G) (w : Int) : D := ⟨g,fun _ => 0,w⟩
noncomputable def post (s : Bool) (x : S) : D :=
  ⟨0,fun t => if s=t then U x else 0,if s then 3 else 0⟩
noncomputable def tag (x : S) : Tip → D
  | pin s _ => post s x
  | free _ => solid (U x) 0
def agrees (x : S) : Tip → Prop
  | pin _ c => x.c=c
  | free c => (!x.c)=c
def Ready (l : List K) (a b : Tip) (d : D) : Prop :=
  ∃ x y n g, P x y n g ∧ agrees x a ∧ agrees y b ∧ mass l=n+1 ∧
    d=tag x a+tag y b+solid g (3*n)
def Empty (a : D) := ∀ s x, (a.ports s).row x none=0
noncomputable def joint (x y : S) := solid (E x y) 3

/-- A free choice of opposite-side, equal-color bonds, in any context. -/
inductive Sew : D → D → Prop where
  | stay (a) : Sew a a
  | stitch (s) {x y : S} : x.c=y.c → Sew (post s x+post (!s) y) (joint x y)
  | beside {a b d e} : Sew a b → Sew d e → Sew (a+d) (b+e)
  | seq {a b d} : Sew a b → Sew b d → Sew a d

variable {a b c : Tip} {s col : Bool} {l r : List K} {d e f g : D}
theorem Sew.move (q : Sew d e) (h : d=f) (k : e=g) : Sew f g := h ▸ k ▸ q
theorem Sew.weight (q : Sew d e) : d.w=e.w := by
  induction q with
  | stay => rfl
  | stitch s _ => cases s <;> rfl
  | beside _ _ u v => simp [u,v]
  | seq _ _ u v => exact u.trans v

theorem Ready.flip (p : Ready l a b d) : Ready l b a d := by
  obtain ⟨x,y,n,g,k,u,v,w,e⟩ := p
  exact ⟨_,_,_,_,k.flip,v,u,w,by rw [e]; ac_rfl⟩
theorem Ready.perm (p : Ready l a b d) (h : l.Perm r) : Ready r a b d := by
  unfold Ready at *
  rw [←mass_perm h]
  exact p
theorem Ready.cat (p : Ready l a (pin s col) d) (q : Ready r (pin (!s) col) b e) :
    ∃ f, Sew (d+e) f ∧ Ready (l++r) a b f := by
  obtain ⟨x,u,n,h,k,z,v,w,rfl⟩ := p
  obtain ⟨y,t,m,j,k',z',v',w',rfl⟩ := q
  have c : u.c=y.c := Eq.trans v (Eq.symm z')
  let ctx := tag x a+tag t b+solid h (3*n)+solid j (3*m)
  refine ⟨joint u y+ctx,((Sew.stitch s c).beside (.stay ctx)).move ?_ rfl,_,_,_,_,
    k.cat k' c,z,v',by rw [mass_cat]; omega,?_⟩
  · simp only [ctx,tag]; ac_rfl
  · apply dex <;> intros <;> simp [ctx,joint,solid] <;> first | ac_rfl | omega

/-- A closed component contributes its true tariff, including common
    edges. Its normalization differs by -6, -2, or +2. -/
theorem Ready.close (p : Ready l (pin s col) (pin (!s) col) d) :
    ∃ a i, Sew d a ∧ Empty a ∧ F a.body i ∧ 2*i=a.w+value l := by
  obtain ⟨x,y,n,g,k,m,t,w,rfl⟩ := p
  have c : x.c=y.c := Eq.trans m (Eq.symm t)
  have v := k.parity
  rw [if_pos c] at v
  refine ⟨_,ring n,(Sew.stitch s c).beside (.stay (solid g (3*n))),?_,F.closed k c,?_⟩
  · simp [Empty,joint,solid]
  · simp only [dw,joint,solid,value,w,ring]
    repeat' split
    all_goals omega
theorem Ready.endpoints {x y : Bool} (p : Ready l (free x) (free y) d) :
    ∃ i, Empty d ∧ F d.body i ∧ 2*i=d.w+ov x y := by
  obtain ⟨u,v,n,g,k,z,o,w,rfl⟩ := p
  simp only [agrees] at z o
  subst x; subst y
  refine ⟨_,?_,F.opened k,?_⟩
  · simp [Empty,tag,solid]
  · have := k.parity
    simp [fee,tag,solid,ov]
    split <;> split at this <;> first | omega | simp_all

inductive Source : List K → D → Prop where
  | nil : Source [] 0
  | atom {k : K} {a} : Ready [k] k.L k.R a → Source [k] a
  | add {l r d e} : Source l d → Source r e → Source (l++r) (d+e)

theorem Source.take {k : K} (p : Source l d) (m : k ∈ l) :
    ∃ a b, d=a+b ∧ Ready [k] k.L k.R a ∧ Source (l.erase k) b := by
  induction p with
  | nil => simp at m
  | @atom z a r =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,_,(d0 _).symm,r,by simp; exact .nil⟩
  | @add l r d e p q ih jh =>
    by_cases h : k∈l
    · obtain ⟨a,b,v,u,w⟩ := ih h
      rw [List.erase_append_left _ h]
      exact ⟨_,_,by rw [v]; ac_rfl,u,w.add q⟩
    · obtain ⟨a,b,v,u,w⟩ := jh (by simpa [h] using m)
      rw [List.erase_append_right _ h]
      exact ⟨_,_,by rw [v]; ac_rfl,u,p.add w⟩

theorem Source.empty (p : Source l d) (e : l=[]) : d=0 := by
  induction p with
  | nil => rfl
  | atom => contradiction
  | add _ _ ih jh =>
    simp at e
    simp [ih e.1,jh e.2]

theorem Source.perm (p : Source l d) (e : l.Perm r) : Source r d := by
  induction r generalizing l d with
  | nil => rw [p.empty (by simpa using e)]; exact .nil
  | cons k r ih =>
    have m := e.mem_iff.mpr (.head _)
    obtain ⟨a,b,rfl,u,w⟩ := p.take m
    have q : (l.erase k).Perm r := List.Perm.cons_inv ((List.perm_cons_erase m).symm.trans e)
    exact (Source.atom u).add (ih w q)

theorem Source.split (p : Source (l++r) d) :
    ∃ a b, d=a+b ∧ Source l a ∧ Source r b := by
  induction l generalizing d with
  | nil => exact ⟨0,_,(zd _).symm,.nil,p⟩
  | cons k l ih =>
    obtain ⟨a,b,v,u,w⟩ := p.take (k:=k) (by simp)
    simp at w
    obtain ⟨x,y,rfl,s,t⟩ := ih w
    exact ⟨_,_,by rw [v]; ac_rfl,(Source.atom u).add s,t⟩

theorem Trail.realize (p : Trail l a b) (q : Source l d) :
    ∃ e, Sew d e ∧ Ready l a b e := by
  induction p generalizing d with
  | leaf k | inv k =>
    obtain ⟨x,y,h,r,t⟩ := q.take (k:=k) (by simp)
    rw [t.empty (by simp),d0] at h
    subst x
    first | exact ⟨_,.stay _,r⟩ | exact ⟨_,.stay _,r.flip⟩
  | perm e _ ih =>
    obtain ⟨x,u,v⟩ := ih (q.perm e.symm)
    exact ⟨_,u,v.perm e⟩
  | cat _ _ ih jh =>
    obtain ⟨x,y,rfl,u,v⟩ := q.split
    obtain ⟨a,z,f⟩ := ih u
    obtain ⟨b,w,g⟩ := jh v
    obtain ⟨c,r,t⟩ := f.cat g
    exact ⟨_,(z.beside w).seq r,t⟩

theorem Packing.realize {i} (p : Packing l i) (q : Source l d) :
    ∃ e j, Sew d e ∧ Empty e ∧ F e.body j ∧ 2*j=d.w+i := by
  induction p generalizing d with
  | nil =>
    rw [q.empty rfl]
    exact ⟨0,0,.stay _,by simp [Empty],.nil,rfl⟩
  | path a =>
    obtain ⟨e,t,u⟩ := a.realize q
    obtain ⟨j,v,g,h⟩ := u.endpoints
    exact ⟨_,_,t,v,g,by rw [t.weight,h]⟩
  | ring a =>
    obtain ⟨s,c,k⟩ := a
    obtain ⟨e,t,u⟩ := k.realize q
    obtain ⟨f,j,z,v,g,h⟩ := u.close
    exact ⟨_,_,t.seq z,v,g,by rw [t.weight,z.weight,h]⟩
  | perm e _ ih => exact ih (q.perm e.symm)
  | add _ _ ih jh =>
    obtain ⟨x,y,rfl,u,v⟩ := q.split
    obtain ⟨a,i,k,z,g,h⟩ := ih u
    obtain ⟨b,j,t,w,f,l⟩ := jh v
    exact ⟨_,_,k.beside t,fun s x => by simp [z s x,w s x],g.plus f,by rw [dw];omega⟩
end Bicolor.Raw
