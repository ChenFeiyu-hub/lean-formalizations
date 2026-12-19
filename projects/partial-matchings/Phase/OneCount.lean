import Phase.OneLoop

/-! The forced list carries multiplicity one, including for an empty remainder. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

open Coupon Tile
variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {h k₀ : Coupon} {cs ds : List Coupon} {q₀ c₀ : Int}

def row (t : Nat → Tile) (r l : List Nat) (u : Score) (p : Contact) :=
  paid t (r++l) (direct (r.map t)+u) p ∧ closes t p r

theorem direct_sum (x y : List Tile) : direct (x++y)=direct x+direct y := by
  apply Score.ext <;> simp [direct,Score.short,s1,s3,total_append]

theorem one_more (m : (x::(r++l)).Nodup) (d : keep (t x)=false) (v : row t r l u p) :
    row t (x::r) l u (join (oneLoop x) p) ∧ cut (join (oneLoop x) p) (r++l)=p := by
  obtain ⟨⟨w,f⟩,a⟩ := v
  have n : ([x]++(r++l)).Nodup := m
  have j := one_fit d
  have e : small (oneLoop x) (join (oneLoop x) p) [x] := fun _ _ _ z => .inl z
  have g : small p (join (oneLoop x) p) (r++l) := fun _ _ _ z => .inr z
  refine ⟨⟨⟨j.union w n,?_⟩,?_⟩,combine_right j w n⟩
  · have k := ((one_scheme d).mono e).add (f.mono g)
    rw [show (x::r).map t=[t x]++r.map t from rfl,direct_sum,show ∀a b c : Score,(a+b)+c=a+(b+c) by
      intro a b c;apply Score.ext <;> simp [Int.add_assoc]]
    exact k
  · intro z h v
    rcases List.mem_cons.mp h with rfl|e
    · exact .inl ⟨rfl,rfl,rfl⟩
    · exact .inr (a z e v)

theorem one_less (d : keep (t x)=false) (v : row t (x::r) l u p) :
    row t r l u (cut p (r++l)) ∧ join (oneLoop x) (cut p (r++l))=p := by
  obtain ⟨⟨w,f⟩,a⟩ := v
  change Fit t ([x]++(r++l)) p at w
  change Scheme t p ([x]++(r++l)) (direct ([t x]++r.map t)+u) at f
  obtain ⟨s,k⟩ := one_inside w (a _ (.head _) d)
  obtain ⟨_,b,e⟩ := w.split s
  obtain ⟨i,j,h,g,q⟩ := f.divide w s
  rw [k] at h
  have z := one_price h rfl d
  rw [z,direct_sum] at q
  have m : j=direct (r.map t)+u := by
    have a := congrArg Score.k q
    have b := congrArg Score.v q
    have c := congrArg Score.u q
    have d := congrArg Score.l q
    apply Score.ext <;> simp only [Score.add_k,Score.add_v,Score.add_u,Score.add_l] at * <;> omega
  exact ⟨⟨⟨b,m ▸ g⟩,fun y h e => ⟨List.mem_append_left _ h,a _ (.tail _ h) e⟩⟩,k ▸ e⟩

theorem direct_count {N : Int} (m : (r++l).Nodup) (d : force t r)
    (u₀ : Count (paid t l u) N) : Count (row t r l u) N := by
  induction r with
  | nil =>
    apply u₀.congr
    intro p
    simp only [row,List.map_nil,List.nil_append,show direct []=0 from rfl,Score.zero_add]
    exact ⟨fun e => ⟨e,by simp [closes]⟩,And.left⟩
  | cons x r ih =>
    have z := ih (List.nodup_cons.mp m).2 (fun _ h => d _ (.tail _ h))
    exact bijective_count z (join (oneLoop x)) (fun p => cut p (r++l))
      (fun _ v => one_more m (d _ (.head _)) v) (fun _ v => one_less (d _ (.head _)) v)

theorem paid_perm (a : l.Perm r) : paid t l u p ↔ paid t r u p :=
  ⟨fun h => ⟨h.1.perm a,h.2.perm a⟩,fun h => ⟨h.1.perm a.symm,h.2.perm a.symm⟩⟩

theorem force_order (t : Nat → Tile) (l : List Nat) :
    ∃ a b,l.Perm (a++b) ∧ force t a ∧ b.map t=clean (l.map t) ∧ direct (a.map t)=direct (l.map t) := by
  let f := fun x => keep (t x)
  have p := (List.filter_append_perm f l).symm.trans List.perm_append_comm
  refine ⟨_,_,p,?_,?_,?_⟩
  · intro x v;simpa [f] using (List.mem_filter.mp v).2
  · clear p
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [clean,List.map_cons,List.filter_cons,f] at *
      cases k : keep (t x) <;> simp [k] at * <;> assumption
  · clear p
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.filter_cons,f,List.map_cons]
      cases k : keep (t x)
      · simp only [Bool.not_false,↓reduceIte,List.map_cons]
        have e := direct_sum [t x] ((l.filter fun x => !f x).map t)
        rw [ih] at e
        exact e.trans (direct_sum [t x] (l.map t)).symm
      · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
        rw [ih]
        have z : direct [t x]=0 := by
          generalize t x=y at *
          match y with
          | across _ 0 | across _ 1 => contradiction
          | across _ (_+2) | plain _ | skew _ _ => rfl
        exact (show direct ([t x]++l.map t)=direct (l.map t) by rw [direct_sum,z,Score.zero_add]).symm

end Bicolor.Phase.Labels
