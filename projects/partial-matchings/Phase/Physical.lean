import Phase.Flux

/-! A board for the residual tiles used by the minimum-price theorem.
Word bit false reads L to R. Labels are occurrence indices, not types. -/
namespace Bicolor.Phase.Incidence
open Directed Directed.Node Routing
open Reading (Choice)
open Raw.Tip
set_option maxHeartbeats 1800000

def address : Raw.Tip → Option Node
  | pin true true => some rf
  | pin false true => some rg
  | pin true false => some bf
  | pin false false => some bg
  | free _ => none

def paint : Raw.Tip → Bool | pin .. => false | free c => c
def endAt (k : Tile) (b : Bool) := if b then k.L else k.R
def locate (k : Tile) (b : Bool) := address (endAt k b)
def tint (k : Tile) (b : Bool) := paint (endAt k b)

theorem tile_live (k : Tile) (b : Bool) :
    locate k b=none → ∃ v,locate k (!b)=some v := by
  have l : ∃ v,address k.L=some v := by
    cases k with
    | plain p =>
      cases p with
      | bar s _ => cases s <;> exact ⟨_,rfl⟩
      | loop s c _ | tail s c _ => cases s <;> cases c <;> exact ⟨_,rfl⟩
    | skew s _ => cases s <;> exact ⟨_,rfl⟩
    | across c _ => cases c <;> exact ⟨_,rfl⟩
  cases b
  · intro;exact l
  · intro h;obtain ⟨_,p⟩ := l
    change address k.L=none at h
    simp [h] at p

def tiles (l : List Tile) (i : Nat) := l.getD i (.plain (.bar true 0))
def board (l : List Tile) : Board :=
  ⟨List.range' 0 l.length,List.nodup_range',fun i => locate (tiles l i),
    fun i => tint (tiles l i),fun _ _ _ => tile_live _ _⟩

theorem recover (l : List Tile) : (board l).ids.map (tiles l)=l := by
  change (List.range' 0 l.length).map (tiles l)=l
  rw [←List.zipIdx_map_snd, List.map_map]
  apply Eq.trans _ (List.zipIdx_map_fst 0 l)
  apply List.map_congr_left
  rintro ⟨k,i⟩ m
  obtain ⟨_,v,e⟩ := List.mem_zipIdx m
  simp at v
  change tiles l i=k
  simpa [tiles,List.getD,List.getElem?_eq_getElem v] using e.symm

def errorsAt (k : Tile) (b : Bool) : Nat :=
  (if (locate k (!b)).isNone && !(tint k (!b)) then 1 else 0) +
  (if (locate k b).isNone && tint k b then 1 else 0)

def safe (r s m e : Int) :=
  mag (r+s)≤2*e ∧ mag r+mag s≤2*e+2*m

theorem single (k : Tile) (b : Bool) :
    safe (excess true k-net true (locate k) b) (excess false k-net false (locate k) b)
       (isBridge k) (errorsAt k b) := by
  cases k
  case' plain p =>
    cases p
    case' bar s n => cases s <;> cases b
    case' loop s c n => cases s <;> cases c <;> cases b
    case' tail s c n =>
      by_cases y : n%2=0 <;> cases s <;> cases c <;> cases b <;>
        simp only [excess,fragment,Tile.L,Tile.R,Raw.K.L,Raw.K.R,errorsAt,net,imbalance,locate,endAt,
          tint,isBridge,Raw.shade,y,↓reduceIte]
  case' skew s n => cases s <;> cases b
  case' across c n => cases c <;> cases b
  all_goals
    simp only [safe,excess,fragment,Tile.L,Tile.R,Raw.K.L,Raw.K.R,errorsAt,net,imbalance,locate,endAt,tint,
      isBridge,↓reduceIte,Bool.false_eq_true] <;> decide

theorem combine {r s m e u v w f : Int} (x : safe r s m e) (y : safe u v w f) :
    safe (r+u) (s+v) (m+w) (e+f) := by
  unfold safe mag at *
  omega

end Bicolor.Phase.Incidence
