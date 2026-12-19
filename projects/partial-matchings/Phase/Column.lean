import Phase.Card

/-! Fix an actual undirected matching of labelled ports. Exactly
2^(q+c) restricted direction words give this matching in the directed sum.
The only inequality required is a lower bound for all balanced words. -/
namespace Bicolor.Phase.Incidence.Board
open Directed
open Reading (Choice Walk)
set_option maxHeartbeats 1400000

def lower (d : Board) (q : Nat) :=
  ∀ a,balanced (d.q a) (d.l a) → q≤d.errors a
def accepted (d : Board) (c : Option Nat) (q : Nat) (a : Choice) (p : Contact) :=
  d.errors a=q ∧ ∃ f,d.route a c f ∧ d.graph a f=p

abbrev Word := List Bool
def seen (d : Board) (c : Option Nat) (q : Nat) (v : Word) (p : Contact) :=
  ∃ a,d.ids.map a=v ∧ d.accepted c q a p
def matching (d : Board) (c : Option Nat) (q : Nat) (p : Contact) :=
  ∃ a,d.accepted c q a p

variable {d : Board} {a b : Choice} {q : Nat} {c : Option Nat} {p : Contact} {f : Map}
  {ws : List Walk}
theorem min_lines (u : d.lower q) (z : d.errors a=q)
    (k : d.route a c f) (h : d.Presents a c f ws) : Reading.odds ws=q := by
  obtain ⟨b,x,r⟩ := Reading.attain (h.labels.symm.nodup d.unique)
  obtain ⟨_,g,_⟩ := k.change ((h.compat _).mp x)
  have y := u b (implied_balance g.1)
  have s : d.aligned a a f := by simp [aligned,turn]
  have v := Reading.contrary_min _ _ ((h.compat _).mpr s)
  rw [h.violation] at r v
  omega

theorem any_word {x y : Choice} (h : d.Presents a c f ws) :
    Reading.encode ws x=Reading.encode ws y ↔ d.ids.map x=d.ids.map y := by
  rw [Reading.same_code,List.map_inj_left]
  unfold Reading.restrictedEq
  exact forall_congr' fun _ => imp_congr h.labels.mem_iff Iff.rfl

theorem reading_word (u : d.lower q) (z : d.errors a=q) (k : d.route a c f)
    (h : d.Presents a c f ws) (b : Choice) :
    Reading.encode ws b∈Reading.readings ws ↔ d.accepted c q b (d.graph a f) := by
  rw [Reading.membership,h.compat,h.violation,min_lines u z k h]
  unfold accepted
  rw [←k.reduce]
  constructor
  · rintro ⟨⟨g,m,r⟩,t⟩;exact ⟨t,g,m,r.symm⟩
  · rintro ⟨t,g,m,r⟩;exact ⟨⟨g,m,r.symm⟩,t⟩

theorem preimages (u : d.lower q) (t : d.mode c) (y : d.matching c q p) :
    Count (fun v => d.seen c q v p) ((2:Nat)^(q+rings c):Nat) := by
  obtain ⟨a,z,f,k,rfl⟩ := y
  obtain ⟨ws,h⟩ := presentation t k
  have size := Reading.count ws
  rw [min_lines u z k h,h.closed] at size
  rw [←size]
  let R := fun code v => ∃ b,Reading.encode ws b=code ∧ d.ids.map b=v
  have g := Reading.realizes (h.labels.symm.nodup d.unique)
  refine Count.transport _ (Reading.distinct _) R ?_ ?_ ?_ ?_
  · intro x m
    obtain ⟨b,e⟩ := g x m
    exact ⟨_,b,e,rfl⟩
  · intro v
    constructor
    · rintro ⟨b,j,r⟩
      exact ⟨_,(reading_word u z k h b).mpr r,b,rfl,j⟩
    · rintro ⟨w,m,b,rfl,j⟩;exact ⟨b,j,(reading_word u z k h b).mp m⟩
  · rintro x _ y _ j ⟨g,rfl,w⟩ ⟨v,rfl,r⟩
    exact (any_word h).mpr (w.trans r.symm)
  · rintro x _ y j ⟨g,w,rfl⟩ ⟨v,r,rfl⟩
    exact (any_word h).mp (w.trans r.symm)

end Bicolor.Phase.Incidence.Board
