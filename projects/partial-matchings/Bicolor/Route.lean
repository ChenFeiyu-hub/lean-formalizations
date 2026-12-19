import Bicolor.Saturate
import Bicolor.Minimum
namespace Bicolor.Many
open Routing End
set_option maxHeartbeats 1000000
variable {α : Type} {g h l : Net α} {i : α} {b : Bool} {a d : End α} {k u : Int}

/-- An actual routing of already directed fragments. The only two
    operations on pins are joining and closing opposite sides of one class. -/
inductive Routed : Net α → Int → Prop where
  | nil : Routed [] 0
  | terminals {a b : Bool} {l u} :
      Routed l u → Routed ((tip a,tip b)::l) (u+if a=b then 1 else 0)
  | close {l u i b} : Routed l u → Routed ((pin i (!b),pin i b)::l) u
  | join {l u i b x y} : Routed ((x,y)::l) u →
      Routed ((x,pin i b)::(pin i (!b),y)::l) u
  | perm {l r : Net α} {u} : l.Perm r → Routed l u → Routed r u

def Achieves (g : Net α) (u : Int) := ∃ h, Mix g h ∧ Routed h u

noncomputable def indicator (x y : End α) : Int := by
  classical
  exact if x=y then 1 else 0

noncomputable def single (i : α) (x : Node α) : Bool := by
  classical
  exact decide (x=.inl i)

theorem account (i : α) (b : Bool) (g : Net α) :
    total (count i b) g - net g (single i) =
    2*(total (fun e => indicator e.2 (pin i b)) g -
       total (fun e => indicator e.1 (pin i (!b))) g) := by
  have one (x : End α) : side i b x-bit (single i (node x)) = -2 * indicator x (pin i (!b)) ∧
      side i b x+bit (single i (node x)) = 2 * indicator x (pin i b) := by
    cases x with
    | tip => simp [bit,indicator,single,node,side]
    | pin j d =>
      by_cases e : j=i <;> cases b <;> cases d <;> simp [bit,indicator,single,node,side,e]
  unfold net
  induction g with
  | nil => simp [total]
  | cons a l ih =>
    have u := (one a.1).1
    have v := (one a.2).2
    simp only [total,count,step]
    omega

theorem pos_mem (f : Link α → End α) (g : Net α) (x : End α) :
    (0<total (fun a => indicator (f a) x) g ↔ ∃ a ∈ g, f a=x) ∧
    0 ≤ total (fun a => indicator (f a) x) g := by
  induction g with
  | nil => simp [total]
  | cons e l ih =>
    rw [total]
    by_cases u : f e=x
    · have k := ih.2
      rw [show indicator (f e) x=1 by simp [indicator,u]]
      exact ⟨⟨fun _=>⟨e,.head _,u⟩,by intros;omega⟩,by omega⟩
    · rw [show indicator (f e) x=0 by simp [indicator,u],Int.zero_add]
      simpa [List.mem_cons,u] using ih

theorem equal_ports (p : Legal g) (v : Conserves g k) (i : α) (b : Bool) :
    (∃ e ∈ g, e.2=pin i b) ↔ ∃ e ∈ g, e.1=pin i (!b) := by
  have h := account i b g
  rw [p,v] at h
  simp [single] at h
  rw [←(pos_mem Prod.snd g _).1,←(pos_mem Prod.fst g _).1]
  omega

theorem Conserves.close (v : Conserves ((pin i (!b),pin i b)::g) k) : Conserves g k :=
  fun f => by simpa [net,total,step,node] using v f
theorem Conserves.join (v : Conserves ((a,pin i b)::(pin i (!b),d)::g) k) :
    Conserves ((a,d)::g) k := by
  intro f
  specialize v f
  simp only [net,total,step,node] at v ⊢;omega

theorem terminal_routes (g : Net α) (p : ∀ e ∈ g, ∀ i b, e.1≠pin i b ∧ e.2≠pin i b) :
    ∃ u, Routed g u ∧ 2*u+2*net g high ≤ T g := by
  induction g with
  | nil => exact ⟨_,.nil,by simp [net,total,T]⟩
  | cons e l ih =>
    obtain ⟨u,t,h⟩ := ih (fun x z => p x (.tail _ z))
    have k := p e (.head _)
    rcases e with ⟨x,y⟩
    cases x with
    | pin i b => exact False.elim ((k i b).1 rfl)
    | tip x =>
      cases y with
      | pin i b => exact False.elim ((k i b).2 rfl)
      | tip y =>
        refine ⟨_,.terminals t,?_⟩
        cases x <;> cases y <;>
          simp [T,net,total,ends,nTip,step,node,high,bit] at h ⊢ <;> omega

theorem route (n : Nat) (v : Conserves g k) (p : Legal g) (len : g.length ≤ n) :
    ∃ u, Routed g u ∧ 2*u+2*k ≤ T g := by
  classical
  induction n generalizing g with
  | zero =>
    have z : g=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst g
    have t := v.cut (f:=high) ⟨rfl,rfl⟩
    exact ⟨_,.nil,by simp [net,total,T] at t ⊢;omega⟩
  | succ n ih =>
    by_cases e : ∃ (a : Link α), a∈g ∧ ∃ i b, a.2=pin i b
    · obtain ⟨⟨x,y⟩,m,i,b,r⟩ := e
      change y=pin i b at r
      subst y
      obtain ⟨⟨s,z⟩,w,d⟩ := (equal_ports p v i b).mp ⟨_,m,rfl⟩
      change s=pin i (!b) at d
      subst s
      obtain ⟨tail,pe⟩ : ∃ tail,g.Perm ((x,pin i b)::tail) := ⟨_,List.perm_cons_erase m⟩
      have l := pe.length_eq
      have h := v.perm pe
      have f := ((Mix.refl g).right pe).legal p
      have a := ((Mix.refl g).right pe).tips
      by_cases x0 : x=pin i (!b)
      · subst x
        have p' : Legal tail := by
          apply Legal.close (b:= !b) (i:=i);simpa using f
        obtain ⟨u,r,k'⟩ := ih h.close p' (by simp at l;omega)
        exact ⟨_,.perm pe.symm (.close r),by rw [a];simpa [T,total,ends,nTip] using k'⟩
      · have em : (pin i (!b),z)∈tail := by
          rcases List.mem_cons.mp (pe.mem_iff.mp w) with l|l
          · exact False.elim (x0 (congrArg Prod.fst l.symm))
          · exact l
        have se := pe.trans ((List.perm_cons_erase em).cons _)
        have seLen := se.length_eq
        have v1 := v.perm se
        have p1 := ((Mix.refl g).right se).legal p
        obtain ⟨u,r,t⟩ := ih v1.join p1.join (by simp at seLen ⊢;omega)
        refine ⟨_,.perm se.symm (.join r),?_⟩
        rw [((Mix.refl g).right se).tips]
        simp only [T,total,ends,nTip] at t ⊢;omega
    · have hh : ∀ a ∈ g, ∀ i b, a.1≠pin i b ∧ a.2≠pin i b := by
        intro a u i b
        refine ⟨fun d => ?_,fun h => e ⟨a,u,i,b,h⟩⟩
        obtain ⟨z,w,r⟩ := (equal_ports p v i (!b)).mpr ⟨a,u,by simpa using d⟩
        exact e ⟨_,w,i,!b,r⟩
      rw [←v.cut (f:=high) ⟨rfl,rfl⟩]
      exact terminal_routes g hh

theorem Routed.boundary (w : Routed g u) {f} (p : IsCut f) :
    T g ≤ 2*u+2*cap g f := by
  induction w with
  | nil => simp [T,total,cap]
  | @terminals a b l u _ ih =>
    cases a <;> cases b <;>
      simp [T,cap,ends,nTip,total,cross,node,p.1,p.2] at ih ⊢ <;> omega
  | close _ ih =>
    simpa [T,cap,ends,nTip,total,cross,node] using ih
  | @join l u i b x y _ ih =>
    have k : cross f (x,y)≤cross f (x,pin i b)+cross f (pin i (!b),y) := by
      unfold cross
      change (if f (node x)=f (node y) then (0:Int) else 1) ≤
        (if f (node x)=f (.inl i) then 0 else 1)+(if f (.inl i)=f (node y) then 0 else 1)
      cases f (node x) <;> cases f (node y) <;> cases f (.inl i) <;> decide
    simp only [T,cap,total,ends,nTip] at ih ⊢;omega
  | perm pe _ ih =>
    unfold T cap
    rw [←total_perm _ pe,←total_perm _ pe]
    exact ih

theorem every_cut (w : Achieves g u) {f} (p : IsCut f) :
    T g≤2*u+2*cap g f := by
  obtain ⟨_,m,r⟩ := w
  rw [m.tips,m.capacity]
  exact r.boundary p

/-- The minimum number of like-signed paths equals half the number of
    terminals minus the minimum augmented cut. Both extrema are attained. -/
theorem odd_cut (p : Legal g) :
    ∃ u f, Minimum (Achieves g) id u ∧ IsCut f ∧
      Minimum IsCut (cap g) (cap g f) ∧ T g=2*u+2*cap g f := by
  obtain ⟨h,k,f,m,v,c,e⟩ := p.saturate
  obtain ⟨u,z,w⟩ := route h.length v (m.legal p) (Nat.le_refl _)
  have a : Achieves g u := ⟨_,m,z⟩
  have t := m.tips
  have d := every_cut a c
  refine ⟨u,f,⟨?_,u,a,rfl⟩,c,⟨?_,f,c,rfl⟩,by omega⟩
  · intro i r
    have := every_cut r c;change u≤i;omega
  · intro b r
    have := every_cut a r;omega
end Bicolor.Many
