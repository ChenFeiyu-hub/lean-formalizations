import Phase.Toggle

/-! The same ranking convention handles paths and a circuit broken at
one distinguished label. A reversal makes the rank decrease on that
component, with the distinguished label always assigned the top rank. -/
namespace Bicolor.Phase.Incidence.Board
open Directed
open Reading (Choice)
set_option maxHeartbeats 1600000

def orderOK (d : Board) (a : Choice) (f : Map) (c : Option Nat) :=
  ∃ r : Map,∀ x,d.key a x → c≠some x → r x<r (f x)
def route (d : Board) (a : Choice) (c : Option Nat) (f : Map) :=
  d.paired a f ∧ d.orderOK a f c

variable {d : Board} {a b : Choice} {f g : Map} {c : Option Nat}
theorem path_iff :
    d.route a none f ↔ legal (d.q a) (d.l a) f := by
  unfold route legal
  apply and_congr_right
  intro _
  apply exists_congr
  intro r
  constructor
  · rintro h ⟨x,v⟩ m;exact h x ⟨v,m⟩ (by simp)
  · rintro h x ⟨v,m⟩ _;exact h (x,v) m

theorem circle_iff {e : Edge} {l : Edges} (u : d.q a=[]) (v : d.l a=e::l) :
    d.route a (some e.label) f ↔ circuit e l f := by
  unfold route paired orderOK key ins
  rw [u,v]
  apply and_congr_right
  intro _
  apply exists_congr
  intro r
  constructor
  · rintro h ⟨x,i⟩ m t;exact h x ⟨_,m⟩ (by simp [Ne.symm t])
  · rintro h x ⟨i,m⟩ t;exact h (x,i) m (by intro k;exact t (congrArg some k.symm))

theorem rerank (p : d.inverse a f g) (h : d.aligned a b f) (o : d.orderOK a f c) :
    d.orderOK b (changed a b f g) c := by
  obtain ⟨r,t⟩ := o
  obtain ⟨n,w⟩ := global_bound d.ids r
  let s (x : Nat) := if c=some x then n+1 else if turn a b x then n-r x else r x
  refine ⟨s,?_⟩
  rintro x ⟨v,m⟩ u
  have bnd := w x (d.in_id m)
  cases z : turn a b x with
  | false =>
    have j := (keep_in z).mp m
    have k := h x ⟨_,j⟩
    have gt := t x ⟨_,j⟩ u
    have l : changed a b f g x=f x := by simp [changed,z]
    rw [l]
    unfold s
    rw [if_neg u,k.symm,z]
    by_cases g₀ : c=some (f x)
    · rw [if_pos g₀];simp;omega
    · simpa [g₀] using gt
  | true =>
    obtain ⟨m',k⟩ := p.2 _ _ ((swap_in z).mp m)
    have y : turn a b (g x)=true := by rw [h _ ⟨_,m'⟩,k,z]
    have l : changed a b f g x=g x := by simp [changed,z]
    rw [l]
    by_cases r₀ : c=some (g x)
    · unfold s;rw [if_neg u,if_pos r₀,z]
      simp;omega
    have q := t _ ⟨_,m'⟩ r₀
    rw [k] at q
    simp [s,z,u,r₀,y]
    omega

theorem route.change (p : d.route a c f) (h : d.aligned a b f) :
    ∃ g,d.route b c g ∧ d.graph a f=d.graph b g := by
  obtain ⟨g,m⟩ := p.1.back
  exact ⟨_,⟨(switched m h).ok,rerank m h p.2⟩,exchange m h⟩

theorem route.reduce (p : d.route a c f) :
    (∃ g,d.route b c g ∧ d.graph a f=d.graph b g) ↔ d.aligned a b f :=
  ⟨fun ⟨_,_,z⟩ => compulsory z,p.change⟩

end Bicolor.Phase.Incidence.Board
