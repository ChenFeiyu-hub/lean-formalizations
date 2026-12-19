import Phase.Unroll

/-! A directed traversal of precisely the same physical bonds. A compatible orientation reads each strand either way. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

def source (f : Choice) (x : Nat) : End := (x,!f x)
def sink (f : Choice) (x : Nat) : End := (x,f x)
inductive Arrow (p : Contact) (f : Choice) : List Nat → End → End → Prop where
  | atom (x) : Arrow p f [x] (source f x) (sink f x)
  | tie {l r a b c d} : Arrow p f l a b → Arrow p f r c d → edge p b c →
      Arrow p f (l++r) a d

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {f g : Choice}

theorem Arrow.strand (h : Arrow p f l a b) : Strand p l a b := by
  induction h with
  | atom x => simpa [source,sink] using Strand.atom (p:=p) x (!f x)
  | tie _ _ e m n => exact .tie m n e

theorem Arrow.labels (h : Arrow p f l a b) :
    a.2=(!f a.1) ∧ b.2=f b.1 := by
  induction h with
  | atom => exact ⟨rfl,rfl⟩
  | tie _ _ _ x y => exact ⟨x.1,y.2⟩

theorem Arrow.switch (h : Arrow p f l a b) (u : ∀ x∈l,g x=f x) : Arrow p g l a b := by
  induction h with
  | atom x => simpa only [source,sink,u x (.head _)] using Arrow.atom (p:=p) (f:=g) x
  | tie _ _ e m n =>
    exact .tie (m (fun x i => u x (List.mem_append_left _ i)))
      (n (fun x i => u x (List.mem_append_right _ i))) e

def glue {α : Type} (l : List Nat) (a b : Nat → α) (x : Nat) := if x∈l then a x else b x

theorem glue_left {α : Type} (a b : Nat → α) (x : Nat) (m : x∈l) : glue l a b x=a x :=
  if_pos m
theorem glue_right {α : Type} (a b : Nat → α) (n : (l++r).Nodup) (x : Nat) (m : x∈r) :
    glue l a b x=b x := if_neg (fun z => (unique n).2.2 _ z m)

theorem Strand.direct (h : Strand p l a b) (n : l.Nodup) : ∃ f,Arrow p f l a b := by
  induction h with
  | atom x i =>
    exact ⟨fun _ => !i,by simpa [source,sink] using Arrow.atom (p:=p) (f:=fun _ => !i) x⟩
  | @tie l r a b c d _ _ e x y =>
    obtain ⟨f,h⟩ := x (unique n).1
    obtain ⟨g,k⟩ := y (unique n).2.1
    exact ⟨glue l f g,.tie (h.switch (glue_left _ _)) (k.switch (glue_right _ _ n)) e⟩

theorem Strand.either (h : Strand p l a b) (w : Fit t s p) (u : consistent p f) :
    Arrow p f l a b ∨ Arrow p f l.reverse b a := by
  induction h with
  | atom x i =>
    by_cases e : i=f x
    · subst i;exact .inr (.atom x)
    · have g : i=(!f x) := by cases i <;> cases m : f x <;> simp_all
      rw [g,Bool.not_not];exact .inl (.atom x)
  | @tie l r a b c d _ _ e x y =>
    rw [List.reverse_append]
    rcases x with x|x <;> rcases y with y|y
    · exact .inl (.tie x y e)
    · have eq := u.follow (x.labels.2 ▸ show p b.1 b.2 c.1 c.2 from e :
          p b.1 (f b.1) c.1 c.2)
      rw [y.labels.2] at eq
      cases v : f c.1 <;> simp [v] at eq
    · have eq := u.before (x.labels.1 ▸ show p b.1 b.2 c.1 c.2 from e :
          p b.1 (!f b.1) c.1 c.2)
      rw [y.labels.1] at eq
      cases v : f c.1 <;> simp [v] at eq
    · exact .inr (.tie y x (w.flip e))

def mis (t : Nat → Tile) (f : Choice) (l : List Nat) :=
  (l.map fun x => errorsAt (t x) (f x)).sum
def startFee : Raw.Tip → Nat | free false => 1 | _ => 0
def endFee : Raw.Tip → Nat | free true => 1 | _ => 0

theorem mis_sum (l r : List Nat) : mis t f (l++r)=mis t f l+mis t f r := by
  induction l with
  | nil => simp [mis]
  | cons x l ih => simp only [List.cons_append,mis,List.map_cons,List.sum_cons,Nat.add_assoc] at *;rw [ih]

theorem mis_perm (h : l.Perm r) : mis t f l=mis t f r := permsum h _

theorem start_def (x : Raw.Tip) : (if (address x).isNone && !(Incidence.paint x) then 1 else 0)=startFee x := by
  cases x with
  | pin s c => cases s <;> cases c <;> rfl
  | free c => cases c <;> rfl
theorem end_def (x : Raw.Tip) : (if (address x).isNone && Incidence.paint x then 1 else 0)=endFee x := by
  cases x with
  | pin s c => cases s <;> cases c <;> rfl
  | free c => cases c <;> rfl

theorem Arrow.error (h : Arrow p f l a b) (w : Fit t s p) :
    mis t f l=startFee (face t a)+endFee (face t b) := by
  induction h with
  | atom x =>
    simp only [mis,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      errorsAt,locate,tint,face,source,sink]
    rw [start_def,end_def]
  | tie _ _ e x y =>
    obtain ⟨_,_,_,_,a,b⟩ := w.ok e
    rw [mis_sum,x,y,a,b]
    simp [endFee,startFee]

theorem Strand.lower (h : Strand p l a b) (w : Fit t s p) (q : consistent p f)
    (x : face t a=free i) (y : face t b=free j) : Raw.ov i j≤(mis t f l:Int) := by
  rcases h.either w q with e|e
  · rw [e.error w,x,y];cases i <;> cases j <;> decide
  · have k := e.error w
    rw [mis_perm (List.reverse_perm l),x,y] at k
    rw [k];cases i <;> cases j <;> decide

end Bicolor.Phase.Labels
