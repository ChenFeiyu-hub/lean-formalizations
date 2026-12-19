import Phase.Gap

/-! The conditional theorem on the original labelled edge lists. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (Problem Analysis Edge full Bij ends bonds countNames holes
  holes_row hole_perm holes_app bonds_app row_add row_zero)

open Raw (Functions links Reaches full_perm functions_iff fours)

variable {p : Problem} {w : Locked p} (a : Data w)

def Data.stock := book a.tiles a.even
def Data.value := a.Df+w.freeCount-3*s1 a.tiles-s3 a.tiles-2*a.stock.k-a.stock.h+
  A a.stock.a a.stock.b a.stock.m+a.stock.c
def Data.readout (s : Short) := answer a.tiles a.even s
def Data.hits (z : State) (s : Short) :=
  Listed a.stock s ∧ report z=a.readout s

theorem Data.formula :
    2*a.value=2*a.Df+3*unassigned a.tiles-oddBefore a.tiles+best a.tiles a.even := by
  have h := ledger a.even
  change 2*(unassigned a.tiles-oddBefore a.tiles)=2*a.stock.m0+a.stock.a+a.stock.b at h
  have eq := A_flow a.stock.valid.bm a.stock.valid.pa a.stock.valid.pb
  have m : a.stock.m=a.stock.m0-2*a.stock.k-2*a.stock.j := rfl
  have adjust : best a.tiles a.even= -6*s1 a.tiles-2*s3 a.tiles+a.stock.target := by
    simp [best,direct,Score.short,Score.charge,Data.stock]
  rw [adjust,Book.target,Data.value,←a.N]
  omega

theorem Data.gap {z} (t : Shape a.tiles z) :
    2*(phi (a.frozen++z)-a.value)=(report z).charge-best a.tiles a.even := by
  have := a.formula
  have := a.bill t
  omega

theorem Data.missed {z r s j} (t : Shape a.tiles z)
    (h : Misses a.tiles (report z) r s j) :
    3*r+s-j≤phi (a.frozen++z)-a.value ∧
    (5*r+1)/2+s≤phi (a.frozen++z)-a.value ∧
    (phi (a.frozen++z)=a.value → r=0 ∧ s=0) := by
  have k := h.lower a.even
  have v := h.sign
  have e := a.gap t
  omega

theorem Data.recognize {z} (t : Shape a.tiles z) :
    a.value≤phi (a.frozen++z) ∧ (phi (a.frozen++z)=a.value ↔ ∃ s,a.hits z s) := by
  obtain ⟨lo,iff⟩ := t.trace.test a.even
  have g := a.gap t
  exact ⟨by omega, Iff.trans (by omega : phi (a.frozen++z)=a.value ↔
    (report z).charge=best a.tiles a.even) iff⟩

theorem Data.unique {s t z} (u : a.hits z s) (v : a.hits z t) : s=t := by
  have e := u.2.symm.trans v.2
  have k := congrArg Score.k e
  have j := congrArg Score.v e
  simp only [readout,answer,Book.result,namedShort,Score.short,Score.rest,
    Score.add_k,Score.add_v] at k j
  exact u.1.unique v.1 (by omega) (by omega)

theorem Data.realize {s : Short} (h : Listed a.stock s) :
    ∃ cs z,w.fills cs ∧ Shape a.tiles z ∧ a.hits z s ∧
      Parts (full p.f p.g (w.pre++cs)) (a.frozen++z) ∧
      Minimum (Reaches (full p.f p.g (w.pre++cs))) id a.value := by
  obtain ⟨z,t,e⟩ := h.witness.toShape a.origin
  obtain ⟨cs,f,u⟩ := a.write t
  have k : a.hits z s := ⟨h,e⟩
  have g := (a.recognize t).2.mpr ⟨s,k⟩
  exact ⟨_,_,f,t,k,u,g ▸ a.script f u⟩

def Locked.reachable (w : Locked p) (i : Int) :=
  ∃ cs,w.fills cs ∧ Reaches (full p.f p.g (w.pre++cs)) i

theorem Data.minimum : Minimum w.reachable id a.value := by
  constructor
  · rintro i ⟨cs,h,r⟩
    obtain ⟨z,t,g⟩ := a.read h
    exact Int.le_trans (a.recognize t).1 ((a.script h g).1 i r)
  · obtain ⟨cs,_,h,_,_,_,m⟩ := a.realize (first a.stock)
    obtain ⟨i,r,e⟩ := m.2
    exact ⟨i,⟨cs,h,r⟩,e⟩

theorem min_unique {f : Int → Prop} {u v}
    (p : Minimum f id u) (q : Minimum f id v) : u=v := by
  obtain ⟨i,a,k⟩ := p.2
  obtain ⟨j,b,t⟩ := q.2
  rw [←k,←t]
  exact Int.le_antisymm (k.symm ▸ (p.1 j b)) (t.symm ▸ (q.1 i a))

theorem Data.unambiguous (b : Data w) : a.value=b.value := min_unique a.minimum b.minimum

/-- A pair restricts the entire partial matching. Entries are compared as
an unordered list, and all domains are those of the original Problem. -/
def Locked.respects (w : Locked p) (σ τ : Nat → Nat) :=
  Functions p σ τ ∧ ∃ cs,(links p σ τ).Perm (w.pre++cs)

theorem Locked.remainder {σ τ} (v : w.respects σ τ) :
    ∃ cs,w.fills cs ∧ full p.f p.g (links p σ τ)=full p.f p.g (w.pre++cs) := by
  obtain ⟨h,cs,e⟩ := v
  have u := (functions_iff p σ τ).mp h
  refine ⟨cs,(w.extend _).mpr ⟨(e.symm.map _).trans u.1,(e.symm.map _).trans u.2⟩,full_perm _ _ e⟩

theorem Locked.functions {cs} (v : w.fills cs) :
    ∃ σ τ,w.respects σ τ ∧ full p.f p.g (links p σ τ)=full p.f p.g (w.pre++cs) := by
  obtain ⟨σ,τ,h,e⟩ := Raw.Bij.functions (p:=p) ((w.extend _).mp v)
  exact ⟨σ,τ,⟨h,_,e⟩,full_perm _ _ e⟩

def Locked.accepts (w : Locked p) (i : Int) :=
  ∃ σ τ,w.respects σ τ ∧ Reaches (full p.f p.g (links p σ τ)) i

theorem Locked.all_costs (w : Locked p) : w.accepts=w.reachable := by
  funext i;apply propext
  constructor
  · rintro ⟨σ,τ,h,v⟩
    obtain ⟨cs,u,g⟩ := Locked.remainder h
    exact ⟨_,u,by rw [←g];exact v⟩
  · rintro ⟨cs,u,v⟩
    obtain ⟨σ,τ,h,g⟩ := Locked.functions u
    exact ⟨_,_,h,by rw [g];exact v⟩

theorem Data.functions : Minimum w.accepts id a.value :=
  by rw [w.all_costs];exact a.minimum

theorem Data.pair {σ τ} (h : w.respects σ τ) :
    ∃ z, Shape a.tiles z ∧ Parts (full p.f p.g (links p σ τ)) (a.frozen++z) ∧
      (Minimum (Reaches (full p.f p.g (links p σ τ))) id a.value ↔ ∃ s,a.hits z s) := by
  obtain ⟨cs,u,g⟩ := Locked.remainder h
  rw [g]
  obtain ⟨z,t,v⟩ := a.read u
  have f := a.script u v
  exact ⟨_,t,v,by rw [←(a.recognize t).2]; exact
    ⟨fun k => min_unique f k,fun k => k ▸ f⟩⟩

theorem Data.physical (s : Short) :
    Listed a.stock s → ∃ σ τ z,w.respects σ τ ∧ Shape a.tiles z ∧ report z=a.readout s ∧
      Parts (full p.f p.g (links p σ τ)) (a.frozen++z) ∧
      Minimum (Reaches (full p.f p.g (links p σ τ))) id a.value := by
  intro h
  obtain ⟨cs,z,u,t,k,v,f⟩ := a.realize h
  obtain ⟨σ,τ,r,g⟩ := Locked.functions u
  exact ⟨σ,τ,z,r,t,k.2,by rw [g];exact v,by rw [g];exact f⟩

/-- No external decomposition hypothesis. -/
theorem conditional (w : Locked p) :
    let a := setup w
    let x := a.stock
    Minimum w.accepts id (a.Df+w.freeCount-3*s1 a.tiles-s3 a.tiles-2*x.k-x.h+
      A x.a x.b x.m+x.c) := (setup w).functions

end Bicolor.Phase
