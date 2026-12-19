import Bicolor.Minimum
namespace Bicolor.Routing
set_option maxHeartbeats 1300000

/-! Every open port gets a distinct natural label. A bond has a
    color, an F label and a G label. We keep the permutation of the
    *entire* list of (color, side, label), not merely its size. -/

structure Port where
  color : Bool
  side : Bool
  name : Nat
  deriving Repr, DecidableEq
structure Bond where
  color : Bool
  f : Nat
  g : Nat
  deriving Repr, DecidableEq

def Bond.ends (e : Bond) : List Port := [⟨e.color,true,e.f⟩,⟨e.color,false,e.g⟩]
def bond (p : Pin) (start finish : Nat) : Bond :=
  if p.2 then ⟨p.1,start,finish⟩ else ⟨p.1,finish,start⟩

def exposed (rev : Bool) (p : Option Pin) (i : Nat) : List Port :=
  match p with
  | none => []
  | some q => [⟨q.1,if rev then !q.2 else q.2,i⟩]

structure Strand where
  arc : Arc
  a : Nat
  b : Nat
  bonds : List Bond
  deriving Repr, DecidableEq

def Strand.ports (x : Strand) : List Port :=
  exposed false x.arc.src x.a ++ exposed true x.arc.dst x.b ++ x.bonds.flatMap Bond.ends

def Strand.link (x y : Strand) (p : Pin) : Strand :=
  ⟨x.arc.join y.arc,x.a,y.b,bond p y.a x.b :: x.bonds ++ y.bonds⟩

structure Tour where
  mark : Mark
  odds : Int
  bonds : List Bond
  deriving Repr, DecidableEq
def Tour.ports (x : Tour) := x.bonds.flatMap Bond.ends
def Strand.seal (x : Strand) : Tour :=
  ⟨x.arc.mark,odd x.arc,match x.arc.src with
    | none => x.bonds
    | some p => bond p x.a x.b :: x.bonds⟩

/-- A hue always points to a real port. -/
def Shows (h : Hue) (xs : List Port) : Prop :=
  ∀ c, h.has c = true → ∃ p ∈ xs, p.color=c
def Strand.live (x : Strand) := Shows x.arc.hue x.ports
def Tour.live (t : Tour) := Shows t.mark.hue t.ports

theorem Shows.perm {h : Hue} {l r : List Port} (e : Shows h l) (p : l.Perm r) :
    Shows h r := by
  intro c k
  obtain ⟨u,a,b⟩ := e c k
  exact ⟨u,p.mem_iff.mp a,b⟩

theorem Shows.add {h g : Hue} {l r : List Port} (a : Shows h l) (b : Shows g r) :
    Shows (h.merge g) (l++r) := by
  intro c k
  have v : h.has c = true ∨ g.has c = true := by
    cases h <;> cases g <;> cases c <;> simp_all [Hue.merge,Hue.has,Hue.r,Hue.b]
  rcases v with u|u
  · obtain ⟨p,k,t⟩ := a c u
    exact ⟨p,List.mem_append_left _ k,t⟩
  · obtain ⟨p,k,t⟩ := b c u
    exact ⟨p,List.mem_append_right _ k,t⟩

theorem flat_perm {α β} (f : α → List β) {l r : List α} (p : l.Perm r) :
    (l.flatMap f).Perm (r.flatMap f) := by
  induction p with
  | nil => exact .refl _
  | cons a _ ih => simpa using ih.append_left (f a)
  | swap a b t =>
    simp only [List.flatMap_cons,←List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ u v => exact u.trans v

theorem peel {α β} [DecidableEq α] (f : α → β) (l : List α) {a : β} {t : List β}
    (p : (l.map f).Perm (a::t)) :
    ∃ x r, l.Perm (x::r) ∧ f x=a ∧ (r.map f).Perm t := by
  have h := p.mem_iff.mpr (List.mem_cons_self (a:=a) (l:=t))
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp h
  have v := List.perm_cons_erase u
  exact ⟨x,_,v,rfl,List.Perm.cons_inv ((v.map f).symm.trans p)⟩

theorem lift_two {α β} [DecidableEq α] (f : α → β) (l : List α) {a b : β} {t : List β}
    (p : (l.map f).Perm (a::b::t)) :
    ∃ x y r, l.Perm (x::y::r) ∧ f x=a ∧ f y=b ∧ r.map f=t := by
  have lift (l : List α) (t : List β) (h : (l.map f).Perm t) :
      ∃ r, l.Perm r ∧ r.map f=t := by
    induction t generalizing l with
    | nil =>
      have z := h.length_eq
      simp at z
      subst l
      exact ⟨_,.refl _,rfl⟩
    | cons z t ih =>
      obtain ⟨x,r,k,u,v⟩ := peel f l h
      obtain ⟨r',j,w⟩ := ih r v
      exact ⟨_,k.trans (j.cons x),by simp [u,w]⟩
  obtain ⟨x,r,k,u,v⟩ := peel f l p
  obtain ⟨y,r',j,g,w⟩ := peel f r v
  obtain ⟨l',z,q⟩ := lift r' t w
  exact ⟨x,y,l',k.trans ((j.trans (z.cons y)).cons x),u,g,q⟩

theorem Strand.link_perm {x y : Strand} {p : Pin}
    (h : x.arc.dst=some p) (k : y.arc.src=some p) :
    (x.ports++y.ports).Perm (x.link y p).ports := by
  apply List.perm_iff_count.mpr
  intro z
  cases q : p.2 <;>
    simp [Strand.ports,Strand.link,h,k,Arc.join,bond,q,Bond.ends,List.count_append,
      List.count_cons,exposed] <;> omega

theorem Strand.seal_perm {x : Strand} (e : x.arc.src=x.arc.dst) :
    x.ports.Perm x.seal.ports := by
  unfold Strand.ports Tour.ports Strand.seal
  rw [←e]
  cases h : x.arc.src with
  | none => exact .refl _
  | some p =>
    cases q : p.2
    · simp [bond,q,Bond.ends,exposed]; exact .swap _ _ _
    · simp [bond,q,Bond.ends,exposed]

def label (a : Arc) (i : Nat) : Strand := ⟨a,2*i,2*i+1,[]⟩
def labelAll (xs : List Arc) (i : Nat := 0) :=
  (xs.zipIdx i).map (fun z => label z.1 z.2)
def supply (xs : List Arc) (i : Nat := 0) := (labelAll xs i).flatMap Strand.ports

theorem label_shapes (xs : List Arc) (i : Nat) : (labelAll xs i).map Strand.arc = xs := by
  simp only [labelAll,List.map_map]
  exact List.zipIdx_map_fst i xs

theorem supply_unique (xs : List Arc) (i : Nat) :
    (supply xs i).Nodup ∧ ∀ p ∈ supply xs i, 2*i ≤ p.name := by
  induction xs generalizing i with
  | nil => simp [supply,labelAll]
  | cons x xs ih =>
    have ⟨u,v⟩ := ih (i+1)
    rw [show supply (x::xs) i = (label x i).ports++supply xs (i+1) from by
      simp [supply,labelAll,List.zipIdx_cons]]
    have short : ∀ p ∈ (label x i).ports, p.name=2*i ∨ p.name=2*i+1 := by
      cases h : x.src <;> cases k : x.dst <;>
        simp [label,Strand.ports,h,k,exposed]
    have ul : (label x i).ports.Nodup := by
      cases h : x.src <;> cases k : x.dst <;>
        simp [label,Strand.ports,h,k,exposed]
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨ul,u,?_⟩
      intro p a q b e
      subst q
      have := v p b
      have := short p a
      omega
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · have := short p h; omega
      · have := v p h; omega
end Bicolor.Routing
