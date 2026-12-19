import Phase.Closed

/-! Interpret the certificates by following actual successors. A progress
measure exists precisely when every walk leaves the finite set of keys. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000
open Node
open Routing
variable {q : Jobs} {l : Edges} {e : Edge} {u : Job} {v w : Node}

def walk (f : Map) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => walk f n (f x)

def escapes (t : List Nat) (f : Map) := ∀ x∈t,∃ n,walk f n x∉t
def increasing (t : List Nat) (f : Map) := ∃ d : Map,∀ x∈t,d x<d (f x)
def keys (q : Jobs) (l : Edges) := (inputs q l).map Prod.fst

theorem global_bound (t : List Nat) (d : Map) : ∃ n,∀ x∈t,d x<n := by
  induction t with
  | nil => exact ⟨0,by simp⟩
  | cons a t ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨d a+n+1,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have := h x m;omega

theorem least_exit (p : Nat → Prop) (h : ∃ n,p n) :
    ∃ n,p n ∧ ∀ m,p m → n≤m := by
  classical
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃ m,m<n ∧ p m
    · obtain ⟨m,l,r⟩ := b;exact ih m l r
    exact ⟨n,h,fun m r => Nat.le_of_not_gt (fun v => b ⟨_,v,r⟩)⟩

theorem escapes_iff (t : List Nat) (f : Map) : increasing t f ↔ escapes t f := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨b,g⟩ := global_bound t d
    have z (n x : Nat) (c : b≤d x+n) : ∃ m,walk f m x∉t := by
      induction n generalizing x with
      | zero =>
        exact ⟨0,fun r => by have := g x r;omega⟩
      | succ n ih =>
        by_cases m : x∈t
        · obtain ⟨a,w⟩ := ih (f x) (by have := h x m;omega)
          exact ⟨a+1,w⟩
        exact ⟨0,m⟩
    exact fun x _ => z b x (by omega)
  · intro h
    have z (x : Nat) : ∃ n,walk f n x∉t ∧ ∀ m,walk f m x∉t → n≤m := by
      apply least_exit
      by_cases a : x∈t
      · exact h x a
      · exact ⟨0,a⟩
    let d : Map := fun x => Classical.choose (z x)
    have g (x : Nat) : walk f (d x) x∉t ∧ ∀ m,walk f m x∉t → d x≤m :=
      Classical.choose_spec (z x)
    obtain ⟨b,r⟩ := global_bound t d
    refine ⟨fun x => b-d x,?_⟩
    intro x m
    change b-d x<b-d (f x)
    have a := r x m
    have v := (g x).1
    cases w : d x with
    | zero => rw [w] at v;exact False.elim (v m)
    | succ n =>
      rw [w] at v
      have y := (g (f x)).2 n v
      omega

theorem legal_paths (q : Jobs) (l : Edges) (f : Map) :
    legal q l f ↔ bijective q l f ∧ escapes (keys q l) f := by
  rw [←escapes_iff]
  unfold legal acyclic increasing
  apply and_congr_right
  intro _
  apply exists_congr
  intro d
  constructor
  · intro h x m
    obtain ⟨a,v,rfl⟩ := List.mem_map.mp m
    exact h a v
  · exact fun h a v => h a.1 (List.mem_map.mpr ⟨a,v,rfl⟩)

theorem sealed_key (a : sealed l) (m : e∈l) : e.label∈keys [] l := by
  obtain ⟨v,z⟩ := a e m
  have y : (e.label,v)∈inputs [] l :=
    List.mem_filterMap.mpr ⟨_,m,by simp [Edge.go,z]⟩
  exact List.mem_map.mpr ⟨_,y,rfl⟩

theorem stays {f : Map} (a : sealed l) (b : bijective [] l f) (n x : Nat)
    (m : x∈keys [] l) : walk f n x∈keys [] l := by
  induction n generalizing x with
  | zero => exact m
  | succ n ih =>
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp m
    have h := b.mem_iff.mp (List.mem_map.mpr ⟨_,v,rfl⟩)
    obtain ⟨e,t,y⟩ := List.mem_map.mp h
    have g : e.label=f u.1 := congrArg Prod.fst y
    exact ih _ (g ▸ sealed_key a t)

def all_reach (e : Edge) (l : Edges) (f : Map) :=
  ∀ x∈keys [] (e::l),∃ n,walk f n x=e.label

theorem single_orbit (a : sealed (e::l)) (f : Map) :
    circuit e l f ↔ bijective [] (e::l) f ∧ all_reach e l f := by
  let t := (keys [] (e::l)).filter (fun x => x != e.label)
  have r (x : Nat) : x∈t ↔ x∈keys [] (e::l) ∧ x≠e.label := by simp [t]
  unfold circuit
  apply and_congr_right
  intro b
  have p : (∃ d : Map,∀ x∈inputs [] (e::l),x.1≠e.label → d x.1<d (f x.1)) ↔ increasing t f := by
    apply exists_congr
    intro d
    constructor
    · intro h x m
      obtain ⟨v,z⟩ := (r _).mp m
      obtain ⟨u,k,rfl⟩ := List.mem_map.mp v
      exact h u k z
    · intro h u k z
      exact h u.1 ((r _).mpr ⟨List.mem_map.mpr ⟨_,k,rfl⟩,z⟩)
  rw [p,escapes_iff]
  constructor
  · intro h x m
    by_cases z : x=e.label
    · exact ⟨0,z⟩
    obtain ⟨n,u⟩ := h x ((r x).mpr ⟨m,z⟩)
    exact ⟨n,by
      apply Classical.byContradiction
      intro v
      exact u ((r _).mpr ⟨stays a b n _ m,v⟩)⟩
  · intro h x m
    obtain ⟨n,v⟩ := h x ((r x).mp m).1
    exact ⟨n,fun k => ((r _).mp k).2 v⟩

theorem circuit_tables (h : fresh [] (e::l)) (b : balanced [] (e::l)) (a : sealed (e::l)) :
    ∃ z,enumerates z (fun f => bijective [] (e::l) f ∧ all_reach e l f)
      (inputs [] (e::l)) (minor (e::l) e.src*mass (e::l)) := by
  have r : circuit e l=(fun f => bijective [] (e::l) f ∧ all_reach e l f) :=
    funext (fun f => propext (single_orbit a f))
  rw [←r]
  exact closed_count h b a

end Bicolor.Phase.Directed
