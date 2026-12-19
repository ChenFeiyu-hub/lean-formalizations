import Phase.Shape

/-! Taking a partial matching literally. A decomposition after stitching must
retain both boundary rows and all already completed components. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (Problem Analysis Edge full Bij ends bonds countNames holes
  holes_row hole_perm holes_app bonds_app row_add row_zero)


def site : Tip → Bool → Bool → Int
  | pin s c, t, k => if s=t ∧ c=k then 1 else 0
  | free _, _, _ => 0

def sockets (s c : Bool) (k : Tile) := site k.L s c + site k.R s c
def quota (l : List Tile) (s c : Bool) := total (sockets s c) l
def evenSides (l : List Tile) := ∀ c, quota l true c = quota l false c

private def portName (x : S) : Tip → Bool → List S
  | pin s _, b => if s=b then [x] else []
  | free _, _ => []

private theorem names_tag {x : S} {a : Tip} (h : agrees x a) (s : Bool) :
    (tag x a).ports s=holes (portName x a s) ∧
    ∀ c,countNames c (portName x a s)=site a s c := by
  cases a with
  | free => simp [tag,solid,holes,portName,site,countNames,total]
  | pin t k =>
    change x.c=k at h
    by_cases w : t=s <;> simp [tag,post,portName,w,holes,countNames,site,h,total]

variable {l : List Tile} {d : D} {x y : S} {g : G} {n : Nat}

theorem Source.slots (h : Source l d) (s : Bool) :
    ∃ xs, d.ports s=holes xs ∧ ∀ c,countNames c xs=quota l s c := by
  induction h with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | @atom k a r =>
    obtain ⟨x,y,n,g,_,u,v,_,rfl⟩ := r
    obtain ⟨i,m⟩ := names_tag u s
    obtain ⟨j,w⟩ := names_tag v s
    refine ⟨portName x k.L s++portName y k.R s,by rw [dp,dp,i,j,holes_app]; simp [solid],?_⟩
    intro c
    have f := m c
    have t := w c
    unfold countNames at *
    simp only [total_append,quota,total,sockets,f,t,Int.add_zero]
  | add _ _ ih jh =>
    obtain ⟨u,i,m⟩ := ih
    obtain ⟨v,j,w⟩ := jh
    refine ⟨u++v,by rw [holes_app,dp,i,j],?_⟩
    intro c
    have f := m c
    have t := w c
    unfold countNames quota at *
    rw [total_append,total_append,f,t]

theorem Source.identify {xs : List S} {s : Bool} (h : Source l d)
    (w : ∀ i, (d.ports s).row i none=(holes xs).row i none) :
    d.ports s=holes xs ∧ ∀ c,countNames c xs=quota l s c := by
  obtain ⟨v,i,z⟩ := h.slots s
  have p : xs.Perm v := by
    apply List.perm_iff_count.mpr
    intro a
    rw [← holes_row,← holes_row,← i,w]
  exact ⟨i.trans (hole_perm p).symm,fun c => (total_perm _ p).trans (z c)⟩

private theorem original_mass {a b} {t : List Raw.K} (h : Raw.Trail t a b) :
    1 ≤ Raw.mass t ∧
    (Raw.mass t=1 → ∀ s c v j, a=pin s c → b=pin v j → s=v) := by
  induction h with
  | leaf k | inv k =>
    constructor
    · simp [Raw.mass,total];omega
    intro _ s c v j e f
    cases k <;> simp [Raw.K.L,Raw.K.R] at e f <;> simp_all
  | perm p _ ih => rw [←Raw.mass_perm p];exact ih
  | cat _ _ ih jh => rw [Raw.mass_cat];exact ⟨by omega,by intro;omega⟩

private theorem as_tile {a b} {k : Tile} (h : P x y n g)
    (u : agrees x a) (v : agrees y b)
    (i : k.L=a) (j : k.R=b) (e : k.len=n) :
    Source [k] (tag x a+tag y b+solid g (3*n)) := by
  subst a; subst b
  exact .atom ⟨_,_,_,_,h,u,v,by simp [mass,total,e],rfl⟩

private theorem double_same {s t c} (h : P x y n g)
    (u : agrees x (pin s c)) (v : agrees y (pin t c)) :
    ∃ k, Source [k] (tag x (pin s c)+tag y (pin t c)+solid g (3*n)) := by
  have z := h.parity
  have w : x.c=y.c := Eq.trans u (Eq.symm v)
  rw [if_pos w] at z
  by_cases q : s=t
  · subst t
    exact ⟨plain (.loop s c (n/2)),as_tile h u v rfl rfl (by simp [len,Raw.K.len];omega)⟩
  cases s <;> cases t <;> simp at q
  · rw [dc (tag x _) (tag y _)]
    exact ⟨across c (n/2),as_tile h.flip v u rfl rfl (by simp [len];omega)⟩
  · exact ⟨across c (n/2),as_tile h u v rfl rfl (by simp [len];omega)⟩

private theorem double_diff {s t} (h : P x y n g)
    (u : agrees x (pin s true)) (v : agrees y (pin t false))
    (small : n=0 → s=t) :
    ∃ k, Source [k] (tag x (pin s true)+tag y (pin t false)+solid g (3*n)) := by
  have z := h.parity
  have w : x.c≠y.c := by simp only [agrees] at u v; simp [u,v]
  rw [if_neg w] at z
  by_cases q : s=t
  · subst t
    exact ⟨plain (.bar s (n/2)),as_tile h u v rfl rfl (by simp [len,Raw.K.len];omega)⟩
  have r : (!s)=t := by cases s <;> cases t <;> simp_all
  have nn : n≠0 := fun h0 => q (small h0)
  exact ⟨skew s (n/2-1),as_tile h u v rfl (by simp [R,r]) (by simp [len];omega)⟩

private theorem anchored {t : List Raw.K} {s c a}
    (tr : Raw.Trail t (pin s c) a) (p : Raw.Ready t (pin s c) a d) :
    ∃ k, Source [k] d := by
  obtain ⟨x,y,n,g,h,u,v,e,rfl⟩ := p
  cases a with
  | pin w i =>
    have small := fun (hn : n=0) => (original_mass tr).2 (by omega) _ _ _ _ rfl rfl
    cases c <;> cases i
    · exact double_same h u v
    · rw [dc (tag x _) (tag y _)]
      exact double_diff h.flip v u (fun hn => (small hn).symm)
    · exact double_diff h u v small
    · exact double_same h u v
  | free b =>
    have z := h.parity
    have col : Raw.shade c n=b := by
      simp only [agrees] at u v
      subst c; subst b
      cases j : x.c <;> cases k : y.c <;> simp [Raw.shade,j,k] at z ⊢ <;> simp [z]
    exact ⟨plain (.tail s c n),as_tile h u v rfl (by simp [R,Raw.K.R,col]) rfl⟩

/-- No assumptions on the final shape or optimality. At this point zero
new bonds, some or all of them may have been stitched. -/
theorem repartition {t : List Raw.K} (h : Raw.Build t d) :
    ∃ g bs tiles a, Parts g bs ∧ Source tiles a ∧ d.body=g+a.body ∧
      ∀ b i, (d.ports b).row i none=(a.ports b).row i none := by
  induction h with
  | done z _ _ _ h =>
    obtain ⟨_,p,_⟩ := h
    exact ⟨_,_,[],0,p,.nil,by simp,z⟩
  | perm _ _ ih => exact ih
  | add _ _ ih jh =>
    obtain ⟨g,b,l,a,p,q,u,v⟩ := ih
    obtain ⟨g',b',l',a',p',q',u',v'⟩ := jh
    exact ⟨_,_,_,_,p.plus p',q.add q',by rw [db,u,u',db];ac_rfl,
      fun s i => by rw [dp,dp,row_add,row_add,v,v']⟩
  | @live l a b d t p =>
    cases a with
    | pin =>
      obtain ⟨_,w⟩ := anchored t p
      exact ⟨0,[],_,_,.nil,w,by simp,fun _ _ => rfl⟩
    | free =>
      cases b with
      | pin =>
        obtain ⟨_,w⟩ := anchored t.flip p.flip
        exact ⟨0,[],_,_,.nil,w,by simp,fun _ _ => rfl⟩
      | free =>
        obtain ⟨_,z,_⟩ := p.shape t
        obtain ⟨_,k,_⟩ := p.endpoints
        exact ⟨_,_,[],0,z,.nil,by simp,k⟩

end Bicolor.Phase
