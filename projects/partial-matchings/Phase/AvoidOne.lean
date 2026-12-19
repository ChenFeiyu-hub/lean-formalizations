import Phase.ScreenRow

/-! Minimum cost and count when one legal candidate is forbidden. The empty row is infeasible. Otherwise only the cheapest remaining blocks contribute. -/
namespace Bicolor.Phase.Original
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Labels
open Raw (S G D P Edge U E Parts ends bonds holes agrees tag solid post ga gc d0 da zd dp db sym holes_app holes_row bonds_app Problem links Bij full)
noncomputable section

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
  {f : Nat → Piece} {m : Problem} {w : Locked m} {A : Data w} {e : Edge}
  {es ds : List Edge} {σ τ : Nat → Nat} {h : Short}

variable {d₀ : Int} {x₀ : S} {L : List Edge}

def avoids (w : Locked m) (e : Edge) (i : Int) :=
  ∃ σ τ,w.respects σ τ ∧ e∉links m σ τ ∧
    Raw.Reaches (full m.f m.g (links m σ τ)) i

theorem least_row (w : Locked m) (n : L≠[]) :
    ∃ d, Minimum (fun e => e∈L) (floorAt w) d := by
  induction L with
  | nil => contradiction
  | cons h l ih =>
    by_cases t : l=[]
    · subst l
      exact ⟨floorAt w h,by simp,_,.head _,rfl⟩
    obtain ⟨d,b,z,k,j⟩ := ih t
    rcases Int.le_total (floorAt w h) d with v|v
    · refine ⟨floorAt w h,?_,h,.head _,rfl⟩
      intro e a
      rcases List.mem_cons.mp a with rfl|p
      · exact Int.le_refl _
      · exact Int.le_trans v (b _ p)
    · refine ⟨d,?_,z,.tail _ k,j⟩
      intro e a
      rcases List.mem_cons.mp a with rfl|p
      · exact v
      · exact b _ p

theorem best_other (x : x₀∈w.left) (v : e∈options w x₀)
    (a : Minimum (fun f => f∈(options w x₀).erase e) (floorAt w) d₀) :
    Minimum (avoids w e) id d₀ := by
  constructor
  · rintro i ⟨σ,τ,r,k,t⟩
    obtain ⟨f,p,y⟩ := (except_iff x v r).mpr k
    have m := option_free x (List.mem_of_mem_erase p)
    exact Int.le_trans (a.1 f p)
      ((setup (child w f)).functions.1 i ⟨σ,τ,(child_iff m).mpr ⟨r,y⟩,t⟩)
  · obtain ⟨f,p,d⟩ := a.2
    have g := option_free x (List.mem_of_mem_erase p)
    obtain ⟨i,⟨σ,τ,s,k⟩,j⟩ := (setup (child w f)).functions.2
    obtain ⟨z,b⟩ := (child_iff g).mp s
    exact ⟨i,⟨σ,τ,z,(except_iff x v z).mp ⟨_,p,b⟩,k⟩,j.trans d⟩

/-- Exact price of the best alternative and the number of tables at
that new price. Initial pins remain part of every table. -/
theorem forbid_one (g : free w e) :
    let L := (options w (e.atSide true)).erase e
    (L=[] ∧ ∀ i, ¬avoids w e i) ∨
    (L≠[] ∧ ∃ d, Minimum (fun f => f∈L) (floorAt w) d ∧
        Minimum (avoids w e) id d ∧
        Count (fun es => atPrice w d es ∧ e∉es) (total (mass w d) L)) := by
  intro L
  have h := (option_iff (w:=w) _ e).mpr ⟨rfl,g.2⟩
  by_cases a : L=[]
  · refine Or.inl ⟨a,?_⟩
    rintro i ⟨σ,τ,r,v,_⟩
    obtain ⟨f,p,_⟩ := (except_iff g.1 h r).mpr v
    change f∈L at p
    rw [a] at p
    contradiction
  obtain ⟨d,p⟩ := least_row w a
  have c := selected_count g.1 ((options_nd w _).erase e) List.erase_subset p.1
  exact Or.inr ⟨a,d,p,best_other g.1 h p,c.congr (fun _ => without_iff g.1 h)⟩

end
end Bicolor.Phase.Original
