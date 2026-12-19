import Phase.Readout

/-! With no terminals and one orbit, only a simultaneous reversal is
allowed. In the reading code the names can be listed in any fixed order:
the order of the actual circuit is already enforced by the successor map. -/
namespace Bicolor.Phase.Incidence.Board
open Directed
open Reading (Choice)
set_option maxHeartbeats 1500000

def mode (d : Board) : Option Nat → Prop
  | none => True
  | some x => ∀ a,d.q a=[] ∧ sealed (d.l a) ∧ ∃ e l,d.l a=e::l ∧ e.label=x

variable {d : Board} {a b : Choice} {f : Map} {l : Edges} {e : Edge}
theorem ring_names (u : d.q a=[]) (v : d.l a=e::l) :
    (e.label::l.map Edge.label).Perm d.ids := by
  simpa [names,u,v] using d.labels a

theorem all_keys (p : sealed (d.l a)) (u : d.q a=[]) (x : Nat) :
    d.key a x ↔ x∈d.ids := by
  refine ⟨fun h => h.label,?_⟩
  intro m
  have h := (d.labels a).mem_iff.mpr m
  rw [key_eq,u]
  rw [u] at h
  change x∈(d.l a).map Edge.label at h
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp h
  exact sealed_key p mt

theorem constant (p : sealed (d.l a)) (u : d.q a=[]) (v : d.l a=e::l)
    (r : d.route a (some e.label) f) :
    d.aligned a b f ↔ ∀ x∈d.ids,turn a b x=turn a b e.label := by
  have q := (circle_iff u v).mp r
  have t := (single_orbit (v ▸ p) f).mp q
  constructor
  · intro h x m
    have step (j : Nat) (k : j∈keys [] (e::l)) : turn a b j=turn a b (f j) := by
      apply h
      rw [key_eq,u,v];exact k
    have seq (n j : Nat) (k : j∈keys [] (e::l)) :
        turn a b j=turn a b (walk f n j) := by
      induction n generalizing j with
      | zero => rfl
      | succ n ih =>
        have z : f j∈keys [] (e::l) := stays (v ▸ p) t.1 1 _ k
        exact (step _ k).trans (ih _ z)
    have k := key_eq.mp ((all_keys p u x).mpr m)
    rw [u,v] at k
    obtain ⟨n,z⟩ := t.2 _ k
    exact (seq n _ k).trans (congrArg _ z)
  · intro h x m
    exact (h _ m.label).trans (h _ (r.1.out m).label).symm

theorem only_circle (p : sealed (d.l a)) (u : d.q a=[]) (v : d.l a=e::l)
    (r : d.route a (some e.label) f) : ∃ ws,d.Presents a (some e.label) f ws := by
  let t : Line := ⟨e.label,l.map Edge.label⟩
  have z : t.word.Perm d.ids := ring_names u v
  refine ⟨[t.read a .ring],?_,rfl,?_,?_⟩
  · simpa [Reading.names,Line.names] using z
  · intro b
    rw [constant p u v r]
    simp only [Reading.compatible,List.forall_mem_singleton,Line.follows,Line.mono]
    exact forall_congr' fun i => imp_congr z.mem_iff Iff.rfl
  · intro b
    rw [no_fault d a b u p]
    rfl

theorem presentation {c : Option Nat} (t : d.mode c) (r : d.route a c f) :
    ∃ ws,d.Presents a c f ws := by
  cases c with
  | none => exact linear r
  | some x =>
    obtain ⟨u,p,e,l,v,rfl⟩ := t a
    exact only_circle p u v r

end Bicolor.Phase.Incidence.Board
