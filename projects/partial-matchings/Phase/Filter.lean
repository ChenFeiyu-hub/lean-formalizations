import Phase.Trace

/-! Deleting chains of directly closable pieces, including an entire circuit.
A shortened nonempty walk uses actual opposite-side joints. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (ov tiny fours)


def d1 : Tile → Int | across _ 0 => 1 | _ => 0
def d3 : Tile → Int | across _ 1 => 1 | _ => 0
def keep : Tile → Bool | across _ 0 | across _ 1 => false | _ => true
def clean (l : List Tile) := l.filter keep
def s1 (l : List Tile) := total d1 l
def s3 (l : List Tile) := total d3 l
def direct (l : List Tile) := Score.short (s1 l) (s3 l)

variable {l r : List Tile} {x y : Score} {a b : Tip}

theorem clean_perm (p : l.Perm r) : (clean l).Perm (clean r) := p.filter keep
theorem clean_ok (l : List Tile) : ∀ t ∈ clean l,keep t=true :=
  fun _ u => (List.mem_filter.mp u).2

theorem direct_perm (p : l.Perm r) : direct l=direct r := by
  unfold direct s1 s3;rw [total_perm _ p,total_perm _ p]

theorem direct_add (l r : List Tile) : direct (l++r)=direct l+direct r := by
  apply Score.ext <;> simp [direct,Score.short,s1,s3,total_append]

theorem all_mass (l : List Tile) :
    0≤s1 l ∧ 0≤s3 l ∧ 0≤mass (clean l) ∧ mass l=mass (clean l)+2*s1 l+4*s3 l := by
  induction l with
  | nil => decide
  | cons k l ih =>
    simp only [s1,s3,clean,mass] at *
    match k with
    | across c 0 | across c 1 | across c (n+2) | plain t | skew s n =>
      simp [d1,d3,keep,total,len] at ih ⊢ <;> omega

theorem still_even (h : evenSides l) : evenSides (clean l) := by
  intro c
  have diff (t : List Tile) :
      quota (clean t) true c - quota (clean t) false c=quota t true c-quota t false c := by
    induction t with
    | nil => rfl
    | cons k r ih =>
      simp only [clean,quota] at *
      match k with
      | across i 0 | across i 1 | across i (n+2) | plain t | skew s n =>
        simp [keep,total,sockets,site,Tile.L,Tile.R] at * <;> omega
  have j := diff l
  specialize h c
  omega

def Deleted (t : List Tile) (a b : Tip) :=
  clean t=[] ∧ ∃ i c,a=pin i c ∧ b=pin (!i) c

theorem Trail.prune (h : Trail l a b) : Trail (clean l) a b ∨ Deleted l a b := by
  induction h with
  | leaf k =>
    by_cases w : keep k=true
    · left;simpa [clean,w] using Trail.leaf k
    right
    match k with
    | across c 0 | across c 1 =>
      exact ⟨rfl,true,c,rfl,rfl⟩
    | across _ (_+2) | plain _ | skew .. => simp [keep] at w
  | inv k =>
    by_cases w : keep k=true
    · left;simpa [clean,w] using Trail.inv k
    right
    match k with
    | across c 0 | across c 1 =>
      exact ⟨rfl,false,c,rfl,rfl⟩
    | across _ (_+2) | plain _ | skew .. => simp [keep] at w
  | perm p _ ih =>
    rcases ih with t | ⟨e,j⟩
    · exact .inl (.perm (clean_perm p) t)
    · exact .inr ⟨List.Perm.eq_nil ((clean_perm p).symm.trans (by rw [e])),j⟩
  | @cat a b s c l r _ _ ih jh =>
    have f : clean (l++r) = clean l++clean r := List.filter_append _ _
    rcases ih with u | ⟨ul,t,d,eq,h⟩
    · rcases jh with v | ⟨ur,q,k,p,bq⟩
      · exact .inl (by rw [f];exact .cat u v)
      · cases p
        simp only [Bool.not_not] at bq
        left;rw [f,ur,List.append_nil,bq]; exact u
    · cases h
      rcases jh with v | ⟨ur,q,k,p,bq⟩
      · simp only [Bool.not_not] at v
        left;rw [f,ul,List.nil_append,eq];exact v
      · simp only [Bool.not_not] at p
        cases p
        exact .inr ⟨by rw [f,ul,ur];rfl,t,c,eq,bq⟩

theorem restore (p : Trace (clean l) x) : Trace l (direct l+x) := by
  have atom (i : Tile) (e : keep i=false) : Trace [i] (direct [i]) := by
    have w : Circle [i] ∧ direct [i]=Score.circle (mass [i]) := by
      match i with
      | across c 0 | across c 1 => exact ⟨⟨true,c,.leaf _⟩,rfl⟩
      | across _ (_+2) | plain _ | skew .. => simp [keep] at e
    rw [w.2];exact .ring w.1
  have loop (l : List Tile) :
      Trace (l.filter (fun i => !(keep i))) (direct l) := by
    induction l with
    | nil => exact .nil
    | cons i l ih =>
      cases e : keep i
      · rw [show i::l=[i]++l by rfl,direct_add,List.filter_append]
        exact .add (by simpa [e] using atom i e) ih
      · have a : direct (i::l)=direct l := by
          match i with
          | across _ 0 | across _ 1 => simp [keep] at e
          | across _ (_+2) | plain _ | skew .. => simp [direct,s1,s3,total,d1,d3]
        simpa [e,a] using ih
  exact .perm (List.perm_append_comm.trans (List.filter_append_perm keep l)) (.add (loop l) p)

end Bicolor.Phase
