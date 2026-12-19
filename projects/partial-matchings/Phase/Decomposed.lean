import Phase.Split
import Phase.Conditional

/-! The count of decomposed certificates for an actual listed layer.
A certificate is the unique short-choice table together with one
unordered contact relation per component of the remaining inventory.
Relabelling these addresses back to raw ports is a separate step. -/
namespace Bicolor.Phase.Incidence
open Reading (Choice)
open Selection (Config config H)
open Board (Contact)
set_option maxHeartbeats 1500000

abbrev Codes := Board.Word → Choice
abbrev Certificate := Config × Contact × Contact

def assembly (l : List Tile) := (board l).admissible (anchor l) (oddMin l).toNat
noncomputable def value (l : List Tile) := (board l).orientationSum (anchor l) (oddMin l).toNat
def indexed (r : List Tile) (u v : Codes) :=
  (board (parts r).1).complete u ∧ (board (parts r).2).complete v

theorem indexing (r : List Tile) : ∃u v,indexed r u v := by
  obtain ⟨u,m⟩ := Board.has_complete (board (parts r).1)
  obtain ⟨v,n⟩ := Board.has_complete (board (parts r).2)
  exact ⟨u,v,m,n⟩

def record (x : Book) (s : Short) (r : List Tile) (d : Certificate) :=
  config x s d.1 ∧ assembly (parts r).1 d.2.1 ∧ assembly (parts r).2 d.2.2

def weights (x : Book) (s : Short) := (2:Int)^((x.Q s).toNat+(x.C s).toNat)

theorem powers (m n : Nat) : (2:Int)^(m+n)=(2:Int)^m*(2:Int)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [←Nat.add_assoc,Int.pow_succ,Int.pow_succ _ n,ih,Int.mul_assoc]

theorem together {r : List Tile} (x : Book) (s : Short)
    (p : evenSides r) (q : oddMin r=x.Q s) (c : closedCount r=x.C s)
    {u v : Codes} (z : indexed r u v) :
    ∃ l,Exact l (record x s r) ∧
    (l.length:Int)*weights x s=H x s*value (parts r).1 u*value (parts r).2 v := by
  obtain ⟨f,k,j⟩ := component _ (mode_ok _) z.1
  obtain ⟨g,m,n⟩ := component _ (mode_ok _) z.2
  have a : Count (assembly (parts r).1) f.length := ⟨f,k,rfl⟩
  have b : Count (assembly (parts r).2) g.length := ⟨g,m,rfl⟩
  obtain ⟨l,h,w⟩ := (Selection.labelled_shorts x s).times (a.times b)
  refine ⟨l,h,?_⟩
  have e : (x.Q s).toNat+(x.C s).toNat =
      ((oddMin (parts r).1).toNat+Board.rings (anchor (parts r).1))+
      ((oddMin (parts r).2).toNat+Board.rings (anchor (parts r).2)) := by
    rw [←q,←c,←q_sum p,←c_sum];omega
  unfold value weights
  rw [w,j,n,e,powers]
  ac_rfl

variable {p : Raw.Problem} {w : Locked p} (a : Data w)
theorem layer_count {s : Short} (t : Listed a.stock s) :
    ∃ r, (clean a.tiles).Perm (takeOut s.coupons++r) ∧
      evenSides r ∧ oddMin r=a.stock.Q s ∧ closedCount r=a.stock.C s ∧
      (∀ u v,indexed r u v →
        ∃ l,Exact l (record a.stock s r) ∧ (l.length:Int)*weights a.stock s=
          H a.stock s*value (parts r).1 u*value (parts r).2 v) := by
  have b := t.resources.1
  have z := will_fit b
  have k : Holds (inspect (clean a.tiles) (still_even a.even)) (Raw.tally s.coupons) := by
    rw [z];exact b
  obtain ⟨r,m⟩ := pick k
  obtain ⟨h,q,c⟩ := after_pick (still_even a.even) m
  rw [z] at q c
  exact ⟨r,m,h,q,c,fun _ _ j => together _ _ h q c j⟩

end Bicolor.Phase.Incidence
