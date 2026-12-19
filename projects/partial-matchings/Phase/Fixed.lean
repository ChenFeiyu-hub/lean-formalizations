import Phase.Extract

/-! Pinned edge lists and the exact transfer of every completion. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (Problem Analysis Edge full Bij ends bonds countNames holes
  holes_row hole_perm holes_app bonds_app row_add row_zero)

open Raw (hole_perm Separate Simple deg_add)

structure Locked (p : Problem) where
  pre : List Edge
  left : List S
  right : List S
  onF : p.f.boundary.Perm (ends pre true++left)
  onG : p.g.boundary.Perm (ends pre false++right)

variable {p : Problem} (w : Locked p)

def Locked.fills (cs : List Edge) :=
  (ends cs true).Perm w.left ∧ (ends cs false).Perm w.right

theorem Locked.extend (cs) :
    w.fills cs ↔ Bij p.f p.g (w.pre++cs) := by
  unfold fills Bij
  simp only [ends,List.map_append] at *
  constructor
  · exact fun h => ⟨(h.1.append_left _).trans w.onF.symm,(h.2.append_left _).trans w.onG.symm⟩
  · intro h
    have drop {a b d : List S} (e : (a++b).Perm (a++d)) : b.Perm d := by
      apply List.perm_iff_count.mpr
      intro x
      have eq := e.count_eq x
      rw [List.count_append,List.count_append] at eq
      omega
    exact ⟨drop (h.1.trans w.onF),drop (h.2.trans w.onG)⟩

theorem Locked.balance (c : Bool) : countNames c w.left=countNames c w.right := by
  have same : countNames c (ends w.pre true)=countNames c (ends w.pre false) := by
    generalize w.pre=ps
    induction ps with
    | nil => rfl
    | cons e ps ih =>
      change _+countNames c (ends ps true)=_+countNames c (ends ps false)
      rw [ih]
      rfl
  have h := p.balanced c
  unfold countNames at h same ⊢
  rw [total_perm _ w.onF,total_perm _ w.onG,total_append,total_append,same] at h
  omega

noncomputable def Locked.before := full p.f p.g w.pre + holes w.left + holes w.right

theorem Locked.simple : Simple w.before := by
  intro x
  have u := p.distinct x
  rw [deg_add,←p.f.degree,←p.g.degree,p.f.parts,p.g.parts,hole_perm w.onF,
    hole_perm w.onG,holes_app,holes_app] at u
  simp only [before,full,deg_add,Raw.bonds_degree] at u ⊢
  omega

/-- The initial labels provided to the conditioning operation are exactly
the still unused positions, in addition to those occupied by pre. -/
private theorem sew_prefix (ps : List Edge) (l r : List S) (a : D)
    (f : a.ports true=holes (ends ps true++l)) (g : a.ports false=holes (ends ps false++r)) :
    ∃ b,Sew a b ∧ b.body=a.body+bonds ps ∧ b.ports true=holes l ∧ b.ports false=holes r := by
  induction ps generalizing a with
  | nil => exact ⟨a,.stay _,by simp [bonds],f,g⟩
  | cons q ps ih =>
    let t : D := ⟨a.body,fun s => holes (ends ps s++(if s then l else r)),a.w-3⟩
    have eq : a=post true (q.atSide true)+post false (q.atSide false)+t := by
      apply dex
      · simp [t,post]
      · intro s; cases s <;> simp [g,f,t,post,ends,holes]
      · simp [t,post];omega
    obtain ⟨b,h,k,m,n⟩ := ih t rfl rfl
    refine ⟨_,((Sew.stitch true (show (q.atSide true).c=(q.atSide false).c from rfl)).beside h).move
      eq.symm rfl,?_,by simp [joint,solid,m],by simp [joint,solid,n]⟩
    rw [db,k,bonds]
    simp [joint,t,solid,Edge.edge]
    ac_rfl

structure Data (w : Locked p) where
  fixed : G
  frozen : State
  tiles : List Tile
  table : D
  components : Parts fixed frozen
  origin : Source tiles table
  graph : full p.f p.g w.pre=fixed+table.body
  left : table.ports true=holes w.left
  right : table.ports false=holes w.right

theorem prepare : Nonempty (Data w) := by
  let a := Raw.study p
  obtain ⟨b,h,k,m,n⟩ := sew_prefix w.pre w.left w.right a.data
    (a.left.trans (hole_perm w.onF)) (a.right.trans (hole_perm w.onG))
  have z := Raw.Build.follow (t:=0) h (l:=a.keys) (by rw [d0];exact a.split.source.build)
  rw [d0] at z
  obtain ⟨g,bs,l,d,t,u,v,j⟩ := repartition z
  obtain ⟨xs,q,_⟩ := a.split.hidden.parts
  refine ⟨⟨_,_,_,_,q.plus t,u,?_,?_,?_⟩⟩
  · rw [←a.agreement k,v,ga]
  · exact (u.identify (fun i => by rw [←j,m])).1
  · exact (u.identify (fun i => by rw [←j,n])).1

noncomputable def setup := Classical.choice (prepare w)

variable {w} (a : Data w)
def Data.orphan := a.tiles.map (fun k => Part.P k.len)
def Data.Df := phi (a.frozen++a.orphan)
def Locked.freeCount (w : Locked p) := (w.left.length : Int)

theorem Data.even : evenSides a.tiles := by
  intro c
  have f := (a.origin.identify (s:=true) (xs:=w.left) (fun i => by rw [a.left])).2 c
  have g := (a.origin.identify (s:=false) (xs:=w.right) (fun i => by rw [a.right])).2 c
  rw [←f,←g,w.balance]

theorem Data.initial : Parts w.before (a.frozen++a.orphan) := by
  have u := a.components.plus a.origin.before
  rw [Locked.before,a.graph,ga,ga]
  simp only [expandOpen,a.left,a.right,ga] at u
  exact u

theorem Data.start_price : Minimum (Raw.Reaches w.before) id a.Df :=
  a.initial.price.exact w.simple

theorem Data.final_graph (cs : List Edge) :
    full p.f p.g (w.pre++cs)=a.fixed+(a.table.body+bonds cs) := by
  rw [←ga,←a.graph,full,full,bonds_app,ga (p.f.core+p.g.core)]

theorem Data.read {cs : List Edge} (v : w.fills cs) :
    ∃ z, Shape a.tiles z ∧ Parts (full p.f p.g (w.pre++cs)) (a.frozen++z) := by
  obtain ⟨t,h,j,u⟩ := Sew.ofBonds cs a.table
    (a.left.trans (hole_perm v.1).symm) (a.right.trans (hole_perm v.2).symm)
  obtain ⟨z,b,g⟩ := a.origin.spectrum h j
  rw [u] at b
  exact ⟨z,g,by rw [a.final_graph]; exact a.components.plus b⟩

theorem Data.write {z} (tr : Shape a.tiles z) :
    ∃ cs, w.fills cs ∧ Parts (full p.f p.g (w.pre++cs)) (a.frozen++z) := by
  obtain ⟨d,h,k,t⟩ := tr.realize a.origin
  obtain ⟨cs,u,f⟩ := h.bonds_out
  have v : w.fills cs := by
    constructor
    · apply List.perm_iff_count.mpr
      intro i
      have j := congrArg (fun g => g.row i none) (a.left.symm.trans (f true))
      simpa [holes_row,k true i] using j.symm
    · apply List.perm_iff_count.mpr
      intro i
      have j := congrArg (fun g => g.row i none) (a.right.symm.trans (f false))
      simpa [holes_row,k false i] using j.symm
  rw [u] at t
  exact ⟨cs,v,by rw [a.final_graph];exact a.components.plus t⟩

theorem Data.script {cs z} (v : w.fills cs)
    (h : Parts (full p.f p.g (w.pre++cs)) (a.frozen++z)) :
    Minimum (Raw.Reaches (full p.f p.g (w.pre++cs))) id (phi (a.frozen++z)) :=
  h.price.exact (((w.extend _).mp v).simple p.distinct)
end Bicolor.Phase
