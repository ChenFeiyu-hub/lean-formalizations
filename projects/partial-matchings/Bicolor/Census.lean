import Bicolor.EdgeList
namespace Bicolor.Raw
open Routing Tip K Mode
local instance (priority := 1200) : BEq M := instBEqOfDecidableEq
set_option maxHeartbeats 1800000

def units (c : Bool) : Tip → Int
  | pin _ t => if t=c then 1 else 0
  | free _ => 0
def countPorts (c : Bool) (l : List K) := total (fun k => units c k.L+units c k.R) l
def oddLen (l : List K) := total (fun k => (k.len:Int)%2) l
def countNames (c : Bool) (xs : List S) := total (fun x => if x.c=c then 1 else 0) xs
def weight (s : Bool) (l : List K) : Int :=
  if s then 3*(countPorts true l+countPorts false l) else 0

theorem need_counts (l : List K) (s : Bool) (h : ∀ k∈l,k.side=s) :
    countPorts true l = (need l s B:Int)+2*need l s (L true)+need l s (T true true)+need l s (T true false) ∧
    countPorts false l = (need l s B:Int)+2*need l s (L false)+need l s (T false true)+need l s (T false false) ∧
    oddLen l = (need l s (L true):Int)+need l s (L false)+need l s (T true false)+need l s (T false true) := by
  unfold countPorts oddLen need
  induction l with
  | nil => simp [total]
  | cons k l ih =>
    specialize ih (fun x hx=>h _ (.tail _ hx))
    simp only [K.L,K.R,K.len,units,shade] at ih
    have z := h k (.head _)
    cases k with
    | bar b n =>
      change b=s at z;subst b
      simp [total,K.L,K.R,K.len,units,req,List.count_cons,shade];omega
    | loop b c n =>
      change b=s at z;subst b
      cases c <;> simp [total,K.L,K.R,K.len,units,req,List.count_cons,shade] <;> omega
    | tail b c n =>
      change b=s at z;subst b
      by_cases e : n%2=0 <;> cases c <;>
        simp [total,K.L,K.R,K.len,units,req,List.count_cons,shade,e] <;> omega

theorem census (l : List K) (s : Bool) (h : ∀ k∈l,k.side=s) :
    (sideFace l s).reds=countPorts true l ∧ (sideFace l s).blues=countPorts false l ∧
      (sideFace l s).odd=oddLen l := by
  have ⟨u,v,w⟩ := sizes l s
  simp only [Face.reds,Face.blues,Face.odd,u,v,w]
  exact ⟨(need_counts l s h).1.symm,(need_counts l s h).2.1.symm,(need_counts l s h).2.2.symm⟩

theorem side_union {l r : List K} (s : Bool)
    (h : ∀ k∈r,k.side≠s) : sideFace (l++r) s = sideFace l s := by
  have e (m : Mode) : need (l++r) s m=need l s m := by
    have z : (s,m) ∉ r.map req := by
      intro u
      obtain ⟨k,v,t⟩ := List.mem_map.mp u
      apply h k v
      have z := congrArg Prod.fst t
      cases k <;> exact z
    simp [need,List.count_append,List.count_eq_zero_of_not_mem z]
  have u (k : K) (c : k.side=s) : (l++r).count k=l.count k := by
    have : k∉r := fun w=> h k w c
    simp [List.count_append,List.count_eq_zero_of_not_mem this]
  simp [sideFace,e,u _ (show (bar s 0).side=s from rfl),u _ (show (bar s 1).side=s from rfl),
    u _ (show (loop s true 0).side=s from rfl),u _ (show (loop s false 0).side=s from rfl)]

theorem side_perm {l r : List K} (p : l.Perm r) (s : Bool) : sideFace l s=sideFace r s := by
  have e (m) : need l s m=need r s m := by
    unfold need
    induction p with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.count_cons,ih]
    | swap => simp only [List.map_cons,List.count_cons];omega
    | trans _ _ i j => exact i.trans j
  unfold sideFace
  rw [e,e,e,e,e,e,e,p.count_eq,p.count_eq,p.count_eq,p.count_eq]

noncomputable def mask (m : S → Bool) (g : G) : G :=
  ⟨fun x y => if m x ∧ y=none then g.row x none else 0,
   fun x => if m x then g.row x none else 0⟩
@[simp] theorem mask_zero (m) : mask m 0=0 := by apply ext <;> intros <;> simp [mask]
@[simp] theorem mask_add (m) (g h : G) : mask m (g+h)=mask m g+mask m h := by
  apply ext <;> intros <;> simp [mask] <;> split <;> simp
@[simp] theorem mask_U (m) (x : S) : mask m (U x)=if m x then U x else 0 := by
  apply ext
  · intro i y
    cases e : m x <;> cases y <;> by_cases q : x=i <;> simp [q,mask,U,atRow] <;> simp_all
  · intro i
    cases e : m x <;> by_cases q : x=i <;> simp [q,mask] <;> simp_all
theorem mask_void {g} (m) (h : ∀ x, G.row g x none=0) : mask m g=0 := by
  apply ext <;> intros <;> simp [mask,h]
theorem Input.masked (f : Input) : mask f.selected f.graph=holes f.boundary := by
  have e (es : List Edge) : mask f.selected (bonds es)=0 := by
    apply mask_void
    intro x
    induction es <;> simp [bonds,Edge.edge, *]
  unfold Input.graph Input.boundary
  rw [mask_add,e,zeroAdd]
  generalize f.loose=l
  induction l with
  | nil => simp [holes]
  | cons x xs ih => cases h : f.selected x <;> simp [holes,ih,h]

end Bicolor.Raw
