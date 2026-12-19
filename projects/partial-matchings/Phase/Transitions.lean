import Bicolor.Consequences

/-! Labelled directed transitions. Root arcs are initial tasks, not a
vertex with extra permutations. A schedule always serves the first task.
Arcs ending at the external root have no further task. -/
namespace Bicolor.Phase.Directed
set_option maxHeartbeats 1800000

inductive Node | rf | rg | bf | bg deriving Repr, DecidableEq
abbrev Job := Nat × Node
structure Edge where
  label : Nat
  src : Node
  dst : Option Node
  deriving Repr, DecidableEq
abbrev Jobs := List Job
abbrev Edges := List Edge
abbrev Code := List (Nat × Nat)
abbrev Map := Nat → Nat

def Edge.go (e : Edge) : Option Job := e.dst.map (fun v => (e.label,v))
def Edge.here (e : Edge) : Job := (e.label,e.src)
def next (e : Edge) (q : Jobs) := e.go.toList++q
def inputs (q : Jobs) (l : Edges) := q++l.filterMap Edge.go
def names (q : Jobs) (l : Edges) := q.map Prod.fst++l.map Edge.label
def fresh (q : Jobs) (l : Edges) := (names q l).Nodup
def row (v : Node) (l : Edges) := l.filter (fun e => e.src==v)
def assign (f : Map) (x : Job) : Job := (f x.1,x.2)

def bijective (q : Jobs) (l : Edges) (f : Map) :=
  ((inputs q l).map (assign f)).Perm (l.map Edge.here)

/-- An order on the arc names strictly increasing at all joins. -/
def acyclic (q : Jobs) (l : Edges) (f : Map) :=
  ∃ order : Nat → Nat,∀ a∈inputs q l,order a.1 < order (f a.1)

def legal (q : Jobs) (l : Edges) (f : Map) := bijective q l f ∧ acyclic q l f
def records (f : Map) (u : Code) := ∀ b∈u,f b.1=b.2

def schedules : Nat → Jobs → Edges → List Code
  | 0, [], [] => [[]]
  | 0, _, _ => []
  | _+1, [], [] => [[]]
  | _+1, [], _::_ => []
  | n+1, u::q, l =>
    (row u.2 l).flatMap (fun e =>
      (schedules n (next e q) (l.erase e)).map ((u.1,e.label)::·))

variable {q : Jobs} {l : Edges} {e : Edge} {u : Job} {v : Node} {f : Map}

theorem row_iff : e∈row v l ↔ e∈l ∧ e.src=v := by simp [row]
theorem next_perm (h : e∈l) (q : Jobs) :
    (inputs q l).Perm (inputs (next e q) (l.erase e)) := by
  have p := (List.perm_cons_erase h).filterMap Edge.go
  unfold inputs next
  apply (p.append_left q).trans
  cases a : e.go with
  | none => simp [List.filterMap_cons,a]
  | some x =>
    simp only [List.filterMap_cons,a,Option.toList]
    exact List.perm_middle

theorem used_label {x : Job} (h : x∈inputs q l) : x.1∈names q l := by
  rcases List.mem_append.mp h with k|k
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,k,rfl⟩)
  obtain ⟨e,m,g⟩ := List.mem_filterMap.mp k
  apply List.mem_append_right
  apply List.mem_map.mpr
  cases d : e.dst with
  | none => simp [Edge.go,d] at g
  | some v =>
    simp [Edge.go,d] at g
    exact ⟨_,m,by rw [←g]⟩

theorem fresh.tail (h : fresh (u::q) l) : u.1∉names q l ∧ fresh q l :=
  List.nodup_cons.mp h

theorem fresh.step (h : fresh (u::q) l) (k : e∈l) :
    fresh (next e q) (l.erase e) := by
  have t := h.tail.2
  have p := ((List.perm_cons_erase k).map Edge.label).append_left (q.map Prod.fst)
  have w : (e.label::names q (l.erase e)).Nodup := List.perm_middle.nodup (p.nodup t)
  cases g : e.go with
  | none =>
    have z : next e q=q := by simp [next,g]
    rw [z];exact (List.nodup_cons.mp w).2
  | some y =>
    have r : y.1=e.label := by
      cases v : e.dst <;> simp [Edge.go,v] at g
      rw [←g]
    simpa [fresh,next,names,g,r] using w

theorem fresh.separate (h : fresh (u::q) l) (k : e∈l)
    {x : Job} (m : x∈inputs (next e q) (l.erase e)) : x.1≠u.1 := by
  have v := used_label ((next_perm k q).mem_iff.mpr m)
  exact fun z => h.tail.1 (z ▸ v)

theorem partial_perm (k : e∈l) (z : e.src=u.2) (v : f u.1=e.label) :
    bijective (u::q) l f ↔ bijective (next e q) (l.erase e) f := by
  have p : ((inputs (u::q) l).map (assign f)).Perm
      (e.here::(inputs (next e q) (l.erase e)).map (assign f)) := by
    have w : assign f u=e.here := by simp [assign,Edge.here,z,v]
    change (assign f u::_).Perm _
    rw [w]
    exact ((next_perm k q).map _).cons _
  have t := (List.perm_cons_erase k).map Edge.here
  exact ⟨fun b => List.Perm.cons_inv ((p.symm.trans b).trans t),
    fun b => (p.trans (b.cons _)).trans t.symm⟩

theorem good_step (h : fresh (u::q) l) :
    legal (u::q) l f ↔ ∃ e∈row u.2 l,f u.1=e.label ∧ legal (next e q) (l.erase e) f := by
  constructor
  · rintro ⟨b,d,r⟩
    have m : assign f u∈l.map Edge.here := b.mem_iff.mp (.head _)
    obtain ⟨e,k,j⟩ := List.mem_map.mp m
    have v : f u.1=e.label := (congrArg Prod.fst j).symm
    have z : e.src=u.2 := congrArg Prod.snd j
    exact ⟨e,row_iff.mpr ⟨k,z⟩,v,(partial_perm k z v).mp b,
      d,fun x p => r x (.tail _ ((next_perm k q).mem_iff.mpr p))⟩
  · rintro ⟨e,t,v,b,d,r⟩
    obtain ⟨k,z⟩ := row_iff.mp t
    refine ⟨(partial_perm k z v).mpr b,
      (fun n => if n=u.1 then 0 else d n+1),?_⟩
    intro x m
    have out : f x.1≠u.1 := by
      have all := (partial_perm (q:=q) k z v).mpr b
      have w := all.mem_iff.mp (List.mem_map.mpr ⟨_,m,rfl⟩)
      obtain ⟨g,s,j⟩ := List.mem_map.mp w
      have idx : g.label=f x.1 := congrArg Prod.fst j
      intro eq
      apply h.tail.1
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,s,idx.trans eq⟩)
    rcases List.mem_cons.mp m with rfl|m
    · simp [out]
    · have t := (next_perm k q).mem_iff.mp m
      simp [out,h.separate k t,r x t]

theorem no_source (ne : l≠[]) : ¬legal [] l f := by
  rintro ⟨b,d,p⟩
  have down (e : Edge) (k : e∈l) : ∃ a∈l,d a.label<d e.label := by
    obtain ⟨u,m,j⟩ := List.mem_map.mp (b.mem_iff.mpr (List.mem_map.mpr ⟨_,k,rfl⟩))
    have h := p u m
    rw [show f u.1=e.label from congrArg Prod.fst j] at h
    obtain ⟨a,v,g⟩ := List.mem_filterMap.mp (show u∈l.filterMap Edge.go from m)
    have eq : u.1=a.label := by
      cases s : a.dst <;> simp [Edge.go,s] at g
      rw [←g]
    exact ⟨_,v,eq ▸ h⟩
  have empty (n : Nat) : ∀ e∈l,d e.label≥n := by
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro e k
      obtain ⟨a,u,t⟩ := down e k
      have := ih a u
      omega
  obtain ⟨a,k⟩ := List.exists_mem_of_ne_nil l ne
  have := empty (d a.label+1) a k
  omega

end Bicolor.Phase.Directed
