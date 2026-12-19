import Phase.Reverse

/-! Reversal is legal exactly when both ends of every contact change
direction together. Both actual addresses are kept, including on loops. -/
namespace Bicolor.Phase.Incidence
open Directed
open Reading (Choice)
set_option maxHeartbeats 1500000

def turn (a b : Choice) (i : Nat) := b i != a i
def changed (a b : Choice) (f g : Map) (x : Nat) := if turn a b x then g x else f x
variable {a b : Choice} {f g : Map} {x y : Nat} {v : Node}
theorem still (h : turn a b x=false) : b x=a x := by simpa [turn] using h
theorem other (h : turn a b x=true) : b x=(!a x) := by
  unfold turn at h
  cases u : b x <;> cases w : a x <;> simp_all
theorem opposite_turn (a b : Choice) (i : Nat) : turn a b i=turn b a i := by
  unfold turn;cases a i <;> cases b i <;> rfl

namespace Board
variable {d : Board}
def aligned (d : Board) (a b : Choice) (f : Map) :=
  ∀ x,d.key a x → turn a b x=turn a b (f x)

theorem keep_in (h : turn a b x=false) : (x,v)∈d.ins b ↔ (x,v)∈d.ins a := by
  rw [d.input,d.input,still h]
theorem keep_out (h : turn a b x=false) : (x,v)∈d.outs b ↔ (x,v)∈d.outs a := by
  rw [d.output,d.output,still h]
theorem swap_in (h : turn a b x=true) : (x,v)∈d.ins b ↔ (x,opposite v)∈d.outs a := by
  rw [d.input,d.output,other h,flip_flip]
theorem swap_out (h : turn a b x=true) : (x,v)∈d.outs b ↔ (x,opposite v)∈d.ins a := by
  rw [d.output,d.input,other h,Bool.not_not]

theorem switched (p : d.inverse a f g) (h : d.aligned a b f) :
    d.inverse b (changed a b f g) (changed a b g f) := by
  constructor
  · intro i v m
    cases e : turn a b i with
    | false =>
      have k := (keep_in e).mp m
      obtain ⟨t,r⟩ := p.1 _ _ k
      have z := (h i ⟨_,k⟩).symm.trans e
      simp [changed,e,z,r,(keep_out z).mpr t]
    | true =>
      have k := (swap_in e).mp m
      obtain ⟨t,r⟩ := p.2 _ _ k
      have z : turn a b (g i)=true := by rw [h _ ⟨_,t⟩,r,e]
      simp [changed,e,z,r,(swap_out z).mpr t]
  · intro i v m
    cases e : turn a b i with
    | false =>
      have k := (keep_out e).mp m
      obtain ⟨t,r⟩ := p.2 _ _ k
      have z : turn a b (g i)=false := by rw [h _ ⟨_,t⟩,r,e]
      simp [changed,e,z,r,(keep_in z).mpr t]
    | true =>
      have k := (swap_out e).mp m
      obtain ⟨t,r⟩ := p.1 _ _ k
      have z := (h i ⟨_,k⟩).symm.trans e
      simp [changed,e,z,r,(swap_in z).mpr t]

abbrev Contact := Nat → Bool → Nat → Bool → Prop
def forward (d : Board) (a : Choice) (f : Map) (x : Nat) (r : Bool) (y : Nat) (s : Bool) :=
  d.key a x ∧ f x=y ∧ r=a x ∧ s=(!a y)

def graph (d : Board) (a : Choice) (f : Map) : Contact :=
  fun x r y s => d.forward a f x r y s ∨ d.forward a f y s x r

theorem touch (h : d.key a x) : d.graph a f x (a x) (f x) (!a (f x)) :=
  .inl ⟨h,rfl,rfl,rfl⟩

theorem graph_unique : d.graph a f=d.graph a g ↔ ∀ x,d.key a x → f x=g x := by
  constructor
  · intro z i m
    have e := touch (f:=f) m
    rw [z] at e
    rcases e with p|q
    · exact p.2.1.symm
    · have k := q.2.2.2;cases t : a i <;> simp [t] at k
  · intro z
    funext i r j s
    apply propext
    have w (x r y s) : d.forward a f x r y s ↔ d.forward a g x r y s := by
      unfold forward
      exact and_congr_right fun m => by rw [z _ m]
    unfold graph;rw [w,w]

theorem compulsory {u : Map} (e : d.graph a f=d.graph b u) : d.aligned a b f := by
  intro i m
  have k := touch (f:=f) m
  rw [e] at k
  rcases k with z|z
  · obtain ⟨p,t⟩ := z.2.2
    have s := congrArg Bool.not t
    simp only [Bool.not_not] at s
    simp [turn,p,s]
  · obtain ⟨p,t⟩ := z.2.2
    simp [turn,t,←p]

theorem exchange (p : d.inverse a f g) (h : d.aligned a b f) :
    d.graph a f=d.graph b (changed a b f g) := by
  let u := changed a b f g
  have t (i r j s) : d.forward a f i r j s → d.graph b u i r j s := by
    rintro ⟨⟨v,k⟩,rfl,rfl,rfl⟩
    have y := h i ⟨v,k⟩
    obtain ⟨w,z⟩ := p.1 _ _ k
    cases e : turn a b i with
    | false =>
      have c := y.symm.trans e
      exact .inl ⟨⟨_,(keep_in e).mpr k⟩,by simp [u,changed,e],(still e).symm,by rw [still c]⟩
    | true =>
      have c := y.symm.trans e
      have a' : (f i,opposite v)∈d.ins b := (swap_in c).mpr (by simpa using w)
      exact .inr ⟨⟨_,a'⟩,by simp [u,changed,c,z],(other c).symm,by rw [other e,Bool.not_not]⟩
  have r (i l j s) : d.forward b u i l j s → d.graph a f i l j s := by
    rintro ⟨⟨v,k⟩,rfl,rfl,rfl⟩
    cases e : turn a b i with
    | false =>
      have m := (keep_in e).mp k
      have z := h i ⟨_,m⟩
      have c := z.symm.trans e
      simpa only [u,changed,e,if_false,Bool.false_eq_true,still e,still c] using (touch (f:=f) (x:=i) ⟨v,m⟩)
    | true =>
      obtain ⟨n,w⟩ := p.2 _ _ ((swap_in e).mp k)
      have c : turn a b (g i)=true := by rw [h _ ⟨_,n⟩,w,e]
      have y : u i=g i := by simp [u,changed,e]
      rw [y,other e,other c,Bool.not_not]
      exact .inr ⟨⟨_,n⟩,w,rfl,rfl⟩
  funext i x j y
  apply propext
  exact ⟨fun z => z.elim (t _ _ _ _) (fun m => Or.symm (t _ _ _ _ m)),
    fun z => z.elim (r _ _ _ _) (fun m => Or.symm (r _ _ _ _ m))⟩

end Board
end Bicolor.Phase.Incidence
