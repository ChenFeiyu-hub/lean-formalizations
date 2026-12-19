import Bicolor.Compatibility

namespace Bicolor.Raw
set_option maxHeartbeats 1300000

/-- An ordinary bijection between the indicated finite domains. Values
    of f outside the source domain have no role. -/
def Bijection (a b : List Nat) (f : Nat → Nat) : Prop :=
  (∀ x ∈ a, f x ∈ b) ∧
  (∀ x ∈ a, ∀ y ∈ a, f x=f y → x=y) ∧
  (∀ z ∈ b, ∃ x ∈ a, f x=z)

theorem nd_map {α β : Type} {l : List α} {f : α → β} (p : l.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x=f y → x=y) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp p
    refine List.nodup_cons.mpr ⟨?_,ih m (fun a u b v => inj a (.tail _ u) b (.tail _ v))⟩
    intro h
    obtain ⟨y,w,e⟩ := List.mem_map.mp h
    exact n ((inj y (.tail _ w) x (.head _) e) ▸ w)

theorem nd_inj {α β : Type} {l : List α} {f : α → β} (p : (l.map f).Nodup) :
    ∀ x ∈ l, ∀ y ∈ l, f x=f y → x=y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp p
    intro x hx y hy e
    rcases List.mem_cons.mp hx with rfl|u <;> rcases List.mem_cons.mp hy with rfl|v
    · rfl
    · exact False.elim (n (List.mem_map.mpr ⟨_,v,e.symm⟩))
    · exact False.elim (n (List.mem_map.mpr ⟨_,u,e⟩))
    · exact ih m x u y v e

theorem bij_perm {a b : List Nat} (ha : a.Nodup) (hb : b.Nodup) (f : Nat → Nat) :
    Bijection a b f ↔ (a.map f).Perm b := by
  constructor
  · rintro ⟨into,inj,onto⟩
    apply List.perm_iff_count.mpr
    intro z
    by_cases e : z ∈ b
    · have h := nodup_count _ (nd_map ha inj) z
      have k := nodup_count _ hb z
      have i := List.count_pos_iff.mpr (List.mem_map.mpr (onto z e))
      have j := List.count_pos_iff.mpr e
      omega
    · have j : z ∉ a.map f := by
        intro h
        obtain ⟨x,u,rfl⟩ := List.mem_map.mp h
        exact e (into x u)
      rw [List.count_eq_zero_of_not_mem j,List.count_eq_zero_of_not_mem e]
  · intro v
    exact ⟨fun x h => v.mem_iff.mp (List.mem_map.mpr ⟨x,h,rfl⟩),
      nd_inj (v.symm.nodup hb),fun z h => List.mem_map.mp (v.mem_iff.mpr h)⟩

theorem holes_degree (l : List S) (x : S) : (holes l).deg x=l.count x := by
  induction l <;> simp [holes,List.count_cons, *,Nat.add_comm]

theorem nodup_of_bound (l : List S) (h : ∀ s, l.count s ≤ 1) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro m
      have := List.count_pos_iff.mpr m
      specialize h a
      simp at h
      omega
    · exact ih (fun x => by specialize h x;rw [List.count_cons] at h;omega)

theorem Problem.unique_ports (p : Problem) : p.f.boundary.Nodup ∧ p.g.boundary.Nodup := by
  have h (s : S) : p.f.boundary.count s+p.g.boundary.count s ≤ 1 := by
    have v := p.distinct s
    rw [deg_add,←p.f.degree,←p.g.degree,p.f.parts,p.g.parts,deg_add,deg_add,
      holes_degree,holes_degree] at v
    omega
  exact ⟨nodup_of_bound _ (fun s => by have := h s;omega),
    nodup_of_bound _ (fun s => by have := h s;omega)⟩

def names (c : Bool) (l : List S) := (l.filter (fun x => x.c==c)).map S.id

theorem names_nd {l : List S} (h : l.Nodup) (c) : (names c l).Nodup := by
  refine nd_map (h.sublist (List.filter_sublist)) ?_
  rintro ⟨a,i⟩ ha ⟨b,j⟩ hb e
  have x := (List.mem_filter.mp ha).2
  have y := (List.mem_filter.mp hb).2
  simp at x y e
  rw [x,y,e]

def Functions (p : Problem) (σ τ : Nat → Nat) :=
  Bijection (names true p.f.boundary) (names true p.g.boundary) σ ∧
  Bijection (names false p.f.boundary) (names false p.g.boundary) τ

def cross (σ τ : Nat → Nat) (s : S) : Edge :=
  ⟨s.c,s.id,if s.c then σ s.id else τ s.id⟩
def links (p : Problem) (σ τ : Nat → Nat) := p.f.boundary.map (cross σ τ)

theorem restore_color (l : List S) (c : Bool) :
    (names c l).map (S.mk c)=l.filter (fun x => x.c==c) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨a,i⟩
    by_cases e : a=c <;> simp [names,e] at ih ⊢ <;> exact ih

theorem names_perm (l r : List S) :
    l.Perm r ↔ (names true l).Perm (names true r) ∧ (names false l).Perm (names false r) := by
  constructor
  · intro h
    exact ⟨(h.filter _).map _,(h.filter _).map _⟩
  · rintro ⟨a,b⟩
    have e := (a.map (S.mk true)).append (b.map (S.mk false))
    simp only [restore_color] at e
    have z (s : Bool) : (s==false)= !s := by cases s <;> rfl
    have t (s : Bool) : (s==true)=s := by cases s <;> rfl
    simp only [z,t] at e
    exact (List.filter_append_perm S.c l).symm.trans (e.trans (List.filter_append_perm _ _))

theorem ends_left (σ τ : Nat → Nat) (l : List S) :
    ends (l.map (cross σ τ)) true=l := by
  induction l <;> simp [ends,List.map_map,cross,Edge.atSide,Function.comp_def] at * <;> assumption

theorem ends_colored (σ τ : Nat → Nat) (l : List S) (c : Bool) :
    names c (ends (l.map (cross σ τ)) false)=(names c l).map (if c then σ else τ) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have eq : ends ((x::l).map (cross σ τ)) false =
        (cross σ τ x).atSide false::ends (l.map (cross σ τ)) false := rfl
    rw [eq]
    rcases x with ⟨a,i⟩
    cases a <;> cases c <;>
      simp only [names,cross,Edge.atSide,List.filter_cons,List.map_cons] at ih ⊢ <;> simp_all

theorem functions_iff (p : Problem) (σ τ : Nat → Nat) :
    Functions p σ τ ↔ Bij p.f p.g (links p σ τ) := by
  obtain ⟨a,b⟩ := p.unique_ports
  rw [Functions,bij_perm (names_nd a _) (names_nd b _),bij_perm (names_nd a _) (names_nd b _),
    Bij,links,ends_left,names_perm _ p.g.boundary,ends_colored,ends_colored]
  simp

theorem read_function (cs : List Edge) (d : (ends cs true).Nodup) :
    ∃ f : S → Nat, ∀ x ∈ cs, f (x.atSide true)=x.b := by
  induction cs with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons x l ih =>
    obtain ⟨v,u⟩ := List.nodup_cons.mp d
    obtain ⟨f,k⟩ := ih u
    refine ⟨fun s => if s=x.atSide true then x.b else f s,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · simp
    · have ne : y.atSide true ≠ x.atSide true :=
        fun e => v (List.mem_map.mpr ⟨y,h,e⟩)
      simp [ne,k y h]

theorem Bij.functions {p : Problem} {cs} (v : Bij p.f p.g cs) :
    ∃ σ τ, Functions p σ τ ∧ (links p σ τ).Perm cs := by
  obtain ⟨f,h⟩ := read_function cs (v.1.symm.nodup p.unique_ports.1)
  let σ := fun i => f ⟨true,i⟩
  let τ := fun i => f ⟨false,i⟩
  have w : (ends cs true).map (cross σ τ)=cs := by
    rw [ends,List.map_map]
    conv => rhs;rw [←List.map_id cs]
    apply List.map_inj_left.mpr
    rintro ⟨c,i,j⟩ k
    specialize h _ k
    cases c <;> simp [Function.comp_def,Edge.atSide,cross,σ,τ] at h ⊢ <;> assumption
  have pe : (links p σ τ).Perm cs := by
    have t := v.1.symm.map (cross σ τ)
    rw [w] at t
    exact t
  exact ⟨σ,τ,(functions_iff _ _ _).mpr ⟨(pe.map _).trans v.1,(pe.map _).trans v.2⟩,pe⟩

theorem full_perm {cs ds : List Edge} (f g : Input) (v : cs.Perm ds) :
    full f g cs=full f g ds := by
  have h : bonds cs=bonds ds := by
    induction v with
    | nil => rfl
    | cons _ _ ih => simp [bonds,ih]
    | swap => simp only [bonds];ac_rfl
    | trans _ _ a b => exact a.trans b
  rw [full,full,h]

def FunctionCost (p : Problem) (i : Int) :=
  ∃ σ τ, Functions p σ τ ∧ Reaches (full p.f p.g (links p σ τ)) i

/-- Equality of all feasible costs, not only the minima. -/
theorem same_scripts (p : Problem) : FunctionCost p=ExactCost p := by
  funext i
  apply propext
  constructor
  · rintro ⟨σ,τ,w,v⟩
    exact ⟨_,(functions_iff _ _ _).mp w,v⟩
  · rintro ⟨cs,w,v⟩
    obtain ⟨σ,τ,f,r⟩ := Bij.functions (p:=p) w
    exact ⟨σ,τ,f,by rw [full_perm _ _ r];exact v⟩

/-- The formula on the two independent functions of the paper. -/
theorem pair_bicolor (p : Problem) :
    let x := (study p).cut
    Minimum (fun i => ∃ σ τ,
      Bijection (names true p.f.boundary) (names true p.g.boundary) σ ∧
      Bijection (names false p.f.boundary) (names false p.g.boundary) τ ∧
      Reaches (full p.f p.g (links p σ τ)) i) id (x.D0+x.r-x.h+A x.a x.b x.m+x.c) := by
  have e : Minimum (FunctionCost p) id (study p).cut.value := by rw [same_scripts];exact raw_exact _
  obtain ⟨h,i,⟨σ,τ,⟨u,v⟩,r⟩,k⟩ := e
  exact ⟨fun j ⟨s,t,w,z,m⟩ => h j ⟨s,t,⟨w,z⟩,m⟩,i,⟨σ,τ,u,v,r⟩,k⟩

end Bicolor.Raw
