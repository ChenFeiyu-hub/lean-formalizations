import Phase.PhysicalCount
import Phase.Interval

/-! Number each actual raw path once. Retain its two concrete slot names, its graph, and the proof of its endpoints. -/
namespace Bicolor.Phase.Original
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Labels
open Raw (S G D P Edge U E Parts ends bonds holes agrees tag solid post ga gc d0 da zd dp db sym holes_app holes_row bonds_app Problem links Bij full)
noncomputable section

structure Piece where
  k : Tile
  x : S
  y : S
  g : G
  trace : P x y k.len g
  left : agrees x k.L
  right : agrees y k.R

def Piece.data (v : Piece) := tag v.x v.k.L+tag v.y v.k.R+solid v.g (3*(v.k.len:Int))
def zeroPiece : Piece :=
  ⟨.plain (.bar true 0),⟨true,0⟩,⟨false,0⟩,0,.pt _,rfl,rfl⟩
def kind (f : Nat → Piece) (i : Nat) := (f i).k
def slot (f : Nat → Piece) (a : End) := if a.2 then (f a.1).x else (f a.1).y
def postAt (f : Nat → Piece) (a : End) := tag (slot f a) (face (kind f) a)
def addPieces : List Piece → D
  | [] => 0
  | a::l => a.data+addPieces l
def panel (f : Nat → Piece) (l : List Nat) := addPieces (l.map f)

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
  {f : Nat → Piece} {m : Problem} {w : Locked m} {A : Data w} {e : Edge}
  {es ds : List Edge} {σ τ : Nat → Nat} {h : Short}

theorem slot_colour (f : Nat → Piece) (a : End) : agrees (slot f a) (face (kind f) a) := by
  rcases a with ⟨x,i⟩;cases i
  · exact (f x).right
  · exact (f x).left

theorem pin_colour (u : face (kind f) a=pin i j) : (slot f a).c=j := by
  have h := slot_colour f a
  rw [u] at h;exact h
theorem free_colour (u : face (kind f) a=free j) : (!(slot f a).c)=j := by
  have h := slot_colour f a
  rw [u] at h;exact h

theorem addPieces_sum (a b : List Piece) : addPieces (a++b)=addPieces a+addPieces b := by
  induction a <;> simp [addPieces, *,da]

theorem panel_sum (f : Nat → Piece) (l r : List Nat) :
    panel f (l++r)=panel f l+panel f r := by simp [panel,addPieces_sum]

theorem panel_perm (e : l.Perm r) : panel f l=panel f r := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [panel,addPieces] at ih ⊢;rw [ih]
  | swap => simp only [panel,List.map_cons,addPieces];ac_rfl
  | trans _ _ x y => exact x.trans y

theorem realize_piece {d : D} {a : Tile} (e : Ready [a] a.L a.R d) :
    ∃ v : Piece, v.k=a ∧ v.data=d := by
  obtain ⟨x,y,n,g,p,h,u,m,rfl⟩ := e
  simp [mass,total] at m
  have : n=a.len := by omega
  subst n
  exact ⟨⟨_,x,y,g,p,h,u⟩,rfl,rfl⟩

theorem material {d : D} {a : List Tile} (e : Source a d) :
    ∃ l : List Piece,l.map Piece.k=a ∧ addPieces l=d := by
  induction e with
  | nil => exact ⟨[],rfl,rfl⟩
  | atom p =>
    obtain ⟨v,rfl,rfl⟩ := realize_piece p
    exact ⟨[v],rfl,by simp [addPieces]⟩
  | add _ _ x y =>
    obtain ⟨l,rfl,rfl⟩ := x
    obtain ⟨r,rfl,rfl⟩ := y
    exact ⟨l++r,List.map_append,addPieces_sum _ _⟩

structure Frame (A : Data w) where
  f : Nat → Piece
  ids : List Nat
  unique : ids.Nodup
  inventory : ids.map (kind f)=A.tiles
  stock : panel f ids=A.table

theorem number (A : Data w) : Nonempty (Frame A) := by
  obtain ⟨l,a,b⟩ := material A.origin
  let f := fun i : Nat => l.getD i zeroPiece
  have k : (List.range' 0 l.length).map f=l := by
    rw [←List.zipIdx_map_snd,List.map_map]
    apply Eq.trans _ (List.zipIdx_map_fst 0 l)
    apply List.map_congr_left
    rintro ⟨u,i⟩ m
    obtain ⟨_,v,e⟩ := List.mem_zipIdx m
    simp at v
    change f i=u
    simpa [f,List.getD,List.getElem?_eq_getElem v] using e.symm
  refine ⟨⟨f,List.range' 0 l.length,List.nodup_range',?_,?_⟩⟩
  · have v := congrArg (List.map Piece.k) k
    rw [a] at v
    rw [List.map_map] at v
    exact v
  · rw [panel,k,b]

end
end Bicolor.Phase.Original
