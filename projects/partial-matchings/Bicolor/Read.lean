import Bicolor.Spectra
namespace Bicolor.Raw
open Tip
set_option maxHeartbeats 1600000

inductive Build : List K → D → Prop where
  | live {l a b d} : Trail l a b → Ready l a b d → Build l d
  | done {l d i j} : Empty d → F d.body j → Packing l i → 2*j=d.w+i →
      (∃ a, Parts d.body a ∧ Shape l a) → Build l d
  | add {l r d e} : Build l d → Build r e → Build (l++r) (d+e)
  | perm {l r : List K} {d} : l.Perm r → Build l d → Build r d

variable {l r : List K} {s : Bool} {x y : S} {d e t : D}
theorem Source.build (p : Source l d) : Build l d := by
  induction p with
  | nil => exact .done (by simp [Empty]) .nil .nil rfl ⟨_,.nil,.nil⟩
  | atom p => exact .live (.leaf _) p
  | add _ _ u v => exact .add u v

theorem tag_hit {a} (m : agrees y a) (p : 0<((tag y a).ports s).row x none) :
    y=x ∧ a=pin s x.c := by
  cases a with
  | free => simp [tag,solid] at p
  | pin t c =>
    by_cases h : t=s
    · subst t
      by_cases u : y=x
      · subst y; exact ⟨rfl,by rw [show x.c=c from m]⟩
      · simp [tag,post,u] at p
    · simp [tag,post,h] at p

theorem Build.find (p : Build l d) (u : 0<(d.ports s).row x none) :
    ∃ a b e v, l.Perm (a++b) ∧ d=e+v ∧ Build b v ∧
      ∃ t, Trail a (pin s x.c) t ∧ Ready a (pin s x.c) t e ∧
        ∃ g, e=post s x+g := by
  induction p with
  | done z _ _ _ _ => rw [z] at u; omega
  | perm pe _ ih =>
    obtain ⟨a,b,d,v,j,k,p,r⟩ := ih u
    exact ⟨_,_,_,_,pe.symm.trans j,k,p,r⟩
  | @add l r d e p q ih jh =>
    simp only [dp,row_add] at u
    by_cases h : 0<(d.ports s).row x none
    · obtain ⟨a,b,t,v,j,k,w,z⟩ := ih h
      exact ⟨a,b++r,_,_,by rw [←List.append_assoc];exact j.append_right _,by rw [k];ac_rfl,w.add q,z⟩
    · obtain ⟨a,b,t,v,j,k,w,z⟩ := jh (by omega)
      exact ⟨a,b++l,_,_,by rw [←List.append_assoc];exact List.perm_append_comm.trans (j.append_right _),
        by rw [k];ac_rfl,w.add p,z⟩
  | @live l a b d h k =>
    have emp : Build [] 0 := Source.nil.build
    refine ⟨l,[],d,0,by simp,(d0 _).symm,emp,?_⟩
    have q := k
    obtain ⟨i,j,n,g,w,m,z,_,o⟩ := k
    rw [o] at u
    simp only [dp,row_add,solid,row_zero] at u
    by_cases he : 0<((tag i a).ports s).row x none
    · obtain ⟨rfl,rfl⟩ := tag_hit m he
      exact ⟨_,h,q,_,by rw [o,tag,da]⟩
    · obtain ⟨rfl,rfl⟩ := tag_hit z (s:=s) (x:=x) (by omega)
      exact ⟨_,h.flip,q.flip,tag i a+solid g (3*n),by rw [o,tag]; ac_rfl⟩

theorem Build.pull (p : Build l (post s x+d)) :
    ∃ (a b : List K) (y : S) (n : Nat) (g : G) (v : D) (t : Tip), l.Perm (a++b) ∧ d=tag y t+solid g (3*n)+v ∧
      Build b v ∧ Trail a (pin s x.c) t ∧ P x y n g ∧ agrees y t ∧ mass a=n+1 := by
  obtain ⟨a,b,e,v,j,k,w,t,h,z,f,u⟩ := p.find (s:=s) (x:=x) (by simp [post];omega)
  obtain ⟨i,y,n,g,o,ci,m,q,rfl⟩ := z
  by_cases hi : i=x
  · subst i
    exact ⟨_,_,_,_,_,_,_,j,dcancel (k.trans (by simp only [tag]; ac_rfl)),w,h,o,m,q⟩
  · have v' := congrArg (fun e => (e.ports s).row x none) u
    rw [show tag i (pin s x.c)=post s i from rfl] at v'
    simp [post,solid,hi] at v'
    have eq := tag_hit m (s:=s) (x:=x) (by omega)
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,_,_,_,_,_,_,j,dcancel (k.trans (by simp only [tag]; ac_rfl)),w,h,o.flip,ci,q⟩

theorem Build.stitch (p : Build l (post s x+post (!s) y+d)) (col : x.c=y.c) :
    Build l (joint x y+d) := by
  rw [da] at p
  obtain ⟨a,b,z,n,g,v,t,j,h,w,r,q,m,k⟩ := p.pull
  have u := congrArg (fun e => (e.ports (!s)).row y none) h
  simp only [dp,row_add,solid,row_zero,post,if_true,hu] at u
  by_cases hv : 0<((tag z t).ports (!s)).row y none
  · obtain ⟨rfl,rfl⟩ := tag_hit m hv
    have eq : d=solid g (3*n)+v := dcancel (h.trans (by rw [tag];ac_rfl))
    have done : Build a (joint x z+solid g (3*n)) := by
      refine .done (by simp [Empty,joint,solid]) (F.closed q col) (.ring ⟨s,x.c,by rw [col] at *; exact r⟩) ?_ (closed_shape q col ⟨s,x.c,by rw [col] at *; exact r⟩ k)
      have e := q.parity
      rw [if_pos col] at e
      simp only [dw,joint,solid,value,k,ring]
      repeat' split
      all_goals omega
    rw [eq,←da]
    exact .perm j.symm (done.add w)
  have u' : 0<(v.ports (!s)).row y none := by omega
  obtain ⟨m',f,e,v',pe,eq,t',b',k',o',v0,vh⟩ := w.find u'
  have vs : v=post (!s) y+(v0+v') := by rw [eq,vh,da]
  have ⟨i',j',n',g',d',v2,a',pe',hx,w',r',q',h',k''⟩ :=
    Build.pull (show Build b (post (!s) y+(v0+v')) from vs ▸ w)
  have h0 : d=tag z t+solid g (3*n)+(tag n' a'+solid d' (3*g')+v2) := by
    apply dcancel (a:=post (!s) y)
    rw [h,vs,hx]
    ac_rfl
  rw [h0]
  have R : Trail (a++i') t a' := .cat r.flip (by rw [col];exact r')
  have val : Ready (a++i') t a' (tag z t+tag n' a'+solid (g+E x y+d') (3*(↑(n+g'+1):Int))) :=
    ⟨_,_,_,_,q.flip.cat q' col,m,h',by rw [mass_cat];omega,rfl⟩
  have pl := j.trans (pe'.append_left a)
  rw [←List.append_assoc] at pl
  apply Build.perm pl.symm
  have gg := (Build.live R val).add w'
  exact Eq.mp (congrArg (Build _) (show _ = joint x y+(tag z t+solid g (3*n)+(tag n' a'+solid d' (3*g')+v2)) from by apply dex <;> intros <;> simp [joint,solid] <;> first | ac_rfl | omega)) gg

theorem Build.follow (p : Sew d e) (h : Build l (d+t)) : Build l (e+t) := by
  induction p generalizing t with
  | stay => exact h
  | stitch s c => exact h.stitch c
  | seq _ _ u v => exact v (u h)
  | @beside a b c f _ _ u v =>
    rw [da] at h
    have k := u h
    rw [show b+(c+t)=c+(b+t) by ac_rfl] at k
    have z := v k
    rw [show b+f+t=f+(b+t) by ac_rfl]
    exact z

theorem Build.finish (p : Build l d) (e : Empty d) :
    ∃ i j, Packing l i ∧ F d.body j ∧ 2*j=d.w+i := by
  induction p with
  | done _ f z k _ => exact ⟨_,_,z,f,k⟩
  | perm pe _ ih =>
    obtain ⟨i,j,f,z,k⟩ := ih e
    exact ⟨_,_,.perm pe f,z,k⟩
  | add _ _ ih jh =>
    obtain ⟨i,j,f,z,k⟩ := ih (fun s x => by have := e s x; simp at this; omega)
    obtain ⟨a,b,u,v,w⟩ := jh (fun s x => by have := e s x; simp at this; omega)
    exact ⟨_,_,f.add u,z.plus v,by rw [dw]; omega⟩
  | @live l a b d t q =>
    have r := q
    obtain ⟨x,y,n,g,p,h,k,u,v⟩ := r
    cases a with
    | pin s c =>
      have := e s x; rw [v] at this; simp [tag,post] at this
    | free a =>
      cases b with
      | pin s c =>
        have := e s y; rw [v] at this; simp [tag,post] at this
      | free b =>
        obtain ⟨i,_,f,r⟩ := q.endpoints
        exact ⟨_,_,.path t,f,r⟩

theorem Source.read (q : Source l d) (p : Sew d e) (z : Empty e) :
    ∃ i j, Packing l i ∧ F e.body j ∧ 2*j=d.w+i := by
  have h := Build.follow (t:=0) p (by rw [d0];exact q.build)
  rw [d0] at h
  rw [p.weight]
  exact h.finish z
theorem Build.spectrum (p : Build l d) (e : Empty d) :
    ∃ a, Parts d.body a ∧ Shape l a := by
  induction p with
  | done _ _ _ _ z => exact z
  | perm pe _ ih =>
    obtain ⟨_,h,k⟩ := ih e
    exact ⟨_,h,.perm pe k⟩
  | add _ _ ih jh =>
    obtain ⟨_,h,k⟩ := ih (fun s x => by have := e s x; simp at this; omega)
    obtain ⟨_,u,v⟩ := jh (fun s x => by have := e s x; simp at this; omega)
    exact ⟨_,h.plus u,k.plus v⟩
  | @live l a b d t q =>
    have r := q
    obtain ⟨x,y,n,g,p,h,k,u,v⟩ := r
    cases a with
    | pin s c => have := e s x; rw [v] at this; simp [tag,post] at this
    | free a =>
      cases b with
      | pin s c => have := e s y; rw [v] at this; simp [tag,post] at this
      | free b => exact q.shape t

theorem Source.spectrum (q : Source l d) (p : Sew d e) (z : Empty e) :
    ∃ a, Parts e.body a ∧ Shape l a := by
  have h := Build.follow (t:=0) p (by rw [d0];exact q.build)
  rw [d0] at h
  exact h.spectrum z
end Bicolor.Raw
