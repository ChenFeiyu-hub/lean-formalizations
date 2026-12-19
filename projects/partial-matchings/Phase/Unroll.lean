import Phase.Scheme

/-! Follow any perfect address matching. Each extension consumes one previously unseen name. There is no chosen orientation or decomposition in the input. -/
namespace Bicolor.Phase.Labels
open Routing Incidence Raw.Tip
open Incidence.Board (Contact consistent stopsAt Perfect)
open Reading (Choice)
set_option maxHeartbeats 1900000

variable {t : Nat → Tile} {l r s : List Nat} {p q : Contact} {x y z : Nat}
  {i j k : Bool} {a b c d : End} {u v : Score}

def Finished (t : Nat → Tile) (p : Contact) (l : List Nat) :=
  ∃ a b u,l.Perm (a++b) ∧ 0<a.length ∧ Scheme t p a u

theorem Finished.perm (h : Finished t p l) (m : l.Perm r) : Finished t p r := by
  obtain ⟨a,b,u,d,g⟩ := h
  exact ⟨_,_,_,m.symm.trans d,g⟩

theorem Strand.nonempty (h : Strand p l a b) : 0<l.length := by
  have k := h.ends.1
  cases l with
  | nil => cases k
  | cons => simp

theorem next_end (h : Strand p l a b) (w : Fit t (l++r) p)
    {s c : Bool} (f : face t b=pin s c)
    (step : ∀ {l' r' : List Nat} {a' b'},r'.length<r.length →
      Strand p l' a' b' → Fit t (l'++r') p → Finished t p (l'++r')) :
    Finished t p (l++r) := by
  obtain ⟨⟨x,i⟩,e⟩ := w.hit (List.mem_append_left _ h.ends.2) f
  rcases List.mem_append.mp (w.ok e).2.1 with m|m
  · have v := h.back w (unique w.nd).1 e m
    rw [v] at e
    exact ⟨_,_,_,.refl _,h.nonempty,.ring h e⟩
  · change x∈r at m
    have v := List.perm_cons_erase m
    have eq : (l++r).Perm ((l++[x])++r.erase x) := by
      rw [List.append_assoc];exact v.append_left _
    have z : (r.erase x).length<r.length := by have := v.length_eq;simp at this;omega
    exact (step z (.tie h (.atom x i) e) (w.perm eq)).perm eq.symm

theorem complete_strand (w : Fit t (l++r) p) (h : Strand p l a b) : Finished t p (l++r) := by
  suffices ∀ n,∀ {l r : List Nat},r.length<n → ∀ {a b},Fit t (l++r) p →
      Strand p l a b → Finished t p (l++r) from this _ (Nat.lt_succ_self _) w h
  intro n
  induction n with
  | zero => intro _ _ k;omega
  | succ n ih =>
    intro l r bound a b m z
    cases v : face t b with
    | pin s c => exact next_end z m v (fun k u w => ih (by omega) w u)
    | free j =>
      cases g : face t a with
      | free i => exact ⟨_,_,_,.refl _,z.nonempty,.line z g v⟩
      | pin s c =>
        have rel : (l.reverse++r).Perm (l++r) := (List.reverse_perm l).append_right _
        exact (next_end (z.reverse m) (m.perm rel.symm) g (fun k u w => ih (by omega) w u)).perm rel

theorem Fit.scheme (w : Fit t l p) : ∃ u,Scheme t p l u := by
  suffices ∀ n,∀ {l : List Nat} {p},l.length<n → Fit t l p → ∃ u,Scheme t p l u
    from this _ (Nat.lt_succ_self _) w
  intro n
  induction n with
  | zero => intro _ _ k;omega
  | succ n ih =>
    intro l p bound m
    cases l with
    | nil => exact ⟨_,.nil⟩
    | cons x r =>
      obtain ⟨a,b,u,e,y,z⟩ := complete_strand (r:=r) (l:=[x]) m (.atom x false)
      have f := m.perm e
      have h := z.within f (unique f.nd).1
      have t := e.length_eq
      change (x::r).length=(a++b).length at t
      rw [List.length_append] at t
      obtain ⟨v,k⟩ := ih (by omega) (f.split h).2.1
      exact ⟨_,.perm e.symm (.add z (k.mono uncut))⟩

theorem Scheme.split (h : Scheme t p l u) (w : Fit t s p)
    (nd : l.Nodup) (m : inside p r) :
    ∃ a b x y,l.Perm (a++b) ∧ a⊆r ∧ (∀ i∈b,i∉r) ∧
      Scheme t p a x ∧ Scheme t p b y ∧ u=x+y := by
  induction h with
  | nil => exact ⟨[],[],_,_,.nil,by simp,by simp,.nil,.nil,rfl⟩
  | line k f g =>
    rcases k.connected w m with a|a
    · exact ⟨_,[],_,_,by simp,fun _ v => a _ v,by simp,.line k f g,.nil,by rw [Score.add_zero]⟩
    · exact ⟨[],_,_,_,.refl _,by simp,a,.nil,.line k f g,by rw [Score.zero_add]⟩
  | ring k e =>
    rcases k.connected w m with a|a
    · exact ⟨_,[],_,_,by simp,fun _ v => a _ v,by simp,.ring k e,.nil,by rw [Score.add_zero]⟩
    · exact ⟨[],_,_,_,.refl _,by simp,a,.nil,.ring k e,by rw [Score.zero_add]⟩
  | perm e _ ih =>
    obtain ⟨a,b,x,y,v,k⟩ := ih (e.symm.nodup nd)
    exact ⟨_,_,_,_,e.symm.trans v,k⟩
  | add _ _ ih jh =>
    obtain ⟨a,b,x,y,v,k,z,e,g,rfl⟩ := ih (unique nd).1
    obtain ⟨c,d,f,i,o,j,q,h,t,rfl⟩ := jh (unique nd).2.1
    exact ⟨_,_,_,_,(v.append o).trans (Raw.regroup _ _ _ _),
      fun _ m => (List.mem_append.mp m).elim (fun a => k a) (fun a => j a),
      fun _ m => (List.mem_append.mp m).elim (z _) (q _),
      e.add h,g.add t,by apply Score.ext <;> simp <;> omega⟩

end Bicolor.Phase.Labels
