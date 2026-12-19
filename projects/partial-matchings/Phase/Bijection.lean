import Phase.Character

/-! Lists of physical names with the same inventory have a type-preserving bijection, with a specified inverse on their finite domains. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

variable {α β : Type}

theorem order_by {f : α → β} {l : List α} {r : List β} (v : (l.map f).Perm r) :
    ∃ z,l.Perm z ∧ z.map f=r := by
  classical
  induction r generalizing l with
  | nil =>
    have a : l=[] := by simpa using v
    subst l;exact ⟨[],.nil,rfl⟩
  | cons x r ih =>
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp (v.mem_iff.mpr (.head _))
    have p := List.perm_cons_erase m
    have t := (p.map f).symm.trans v
    rw [List.map_cons,List.perm_cons] at t
    obtain ⟨z,j,e⟩ := ih t
    exact ⟨a::z,p.trans (.cons _ j),by rw [List.map_cons,e]⟩

theorem separate {f : α → β} {l : List α} {r s : List β}
    (v : (l.map f).Perm (r++s)) :
    ∃ a b,l.Perm (a++b) ∧ a.map f=r ∧ b.map f=s := by
  obtain ⟨z,e,g⟩ := order_by v
  refine ⟨z.take r.length,z.drop r.length,by rwa [List.take_append_drop],?_,?_⟩
  · rw [List.map_take,g];simp
  · rw [List.map_drop,g];simp

structure Iso (t : Nat → Tile) (l : List Nat) (u : Nat → Tile) (r : List Nat)
    (f g : Nat → Nat) : Prop where
  forward : (l.map f).Perm r
  back : (r.map g).Perm l
  left : ∀ x∈l,g (f x)=x
  right : ∀ y∈r,f (g y)=y
  kind : ∀ x∈l,u (f x)=t x

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}
variable {k₀ : Nat → Tile} {f g : Nat → Nat}

theorem Iso.toR (e : Iso t l k₀ r f g) (m : x∈l) : f x∈r :=
  e.forward.mem_iff.mp (List.mem_map_of_mem m)
theorem Iso.toL (e : Iso t l k₀ r f g) (m : x∈r) : g x∈l :=
  e.back.mem_iff.mp (List.mem_map_of_mem m)

theorem Iso.inv (e : Iso t l k₀ r f g) : Iso k₀ r t l g f :=
  ⟨e.back,e.forward,e.right,e.left,fun x m => by rw [←e.kind _ (e.toL m),e.right _ m]⟩

theorem Iso.perm (e : Iso t l k₀ r f g) (z : r.Perm s) : Iso t l k₀ s f g :=
  ⟨e.forward.trans z,(z.map g).symm.trans e.back,e.left,fun _ m => e.right _ (z.mem_iff.mpr m),e.kind⟩

theorem aligned_lists (n : l.Nodup) (m : r.Nodup) (h : l.map t=r.map k₀) :
    ∃ f g,Iso t l k₀ r f g := by
  induction l generalizing r with
  | nil =>
    have : r=[] := by simpa using h.symm
    subst r
    exact ⟨id,id,.nil,.nil,by simp,by simp,by simp⟩
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      obtain ⟨i,k⟩ := List.nodup_cons.mp n
      obtain ⟨j,q⟩ := List.nodup_cons.mp m
      obtain ⟨e,v⟩ := List.cons.inj h
      obtain ⟨f,g,z⟩ := ih k q v
      let F := fun x => if x=a then b else f x
      let G := fun y => if y=b then a else g y
      have X (x) (h : x∈l) : F x=f x := if_neg (fun u : x=a => i (u ▸ h))
      have Y (y) (h : y∈r) : G y=g y := if_neg (fun u : y=b => j (u ▸ h))
      have d : F a=b := if_pos rfl
      have p : G b=a := if_pos rfl
      refine ⟨F,G,?_,?_,?_,?_,?_⟩
      · rw [List.map_cons,d,List.map_congr_left X];exact .cons _ z.forward
      · rw [List.map_cons,p,List.map_congr_left Y];exact .cons _ z.back
      · intro x u
        rcases List.mem_cons.mp u with rfl|u
        · rw [d,p]
        · rw [X _ u,Y _ (z.toR u),z.left _ u]
      · intro y u
        rcases List.mem_cons.mp u with rfl|u
        · rw [p,d]
        · rw [Y _ u,X _ (z.toL u),z.right _ u]
      · intro x u
        rcases List.mem_cons.mp u with rfl|u
        · rw [d,e]
        · rw [X _ u,z.kind _ u]

theorem matching_labels (n : l.Nodup) (m : r.Nodup) (h : (l.map t).Perm (r.map k₀)) :
    ∃ f g,Iso t l k₀ r f g := by
  obtain ⟨z,e,w⟩ := order_by h.symm
  obtain ⟨f,g,k⟩ := aligned_lists n (e.nodup m) w.symm
  exact ⟨_,_,k.perm e.symm⟩

end Bicolor.Phase.Labels
