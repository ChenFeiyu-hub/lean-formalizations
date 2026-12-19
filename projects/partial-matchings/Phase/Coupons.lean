import Phase.Sieve
/-! Which short cycles survive? A crossing bridge has signed imbalance
of magnitude two, so the rest of its circle must have mass at least two. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (ov tiny fours)

open Raw (tipWt)
variable {l r : List Tile} {a b : Tip} {x y : Score}

def regular (l : List Tile) := ∀ t ∈ l,keep t=true
theorem regular.part (p : regular (l++r)) : regular l ∧ regular r :=
  ⟨fun _ h => p _ (List.mem_append_left _ h),fun _ h => p _ (List.mem_append_right _ h)⟩

def signed (k : Tile) := tipWt 1 (-1) 0 k.L+tipWt 1 (-1) 0 k.R

theorem Trail.signed_total (h : Trail l a b) :
    total signed l=tipWt 1 (-1) 0 a+tipWt 1 (-1) 0 b := by
  induction h with
  | leaf | inv => simp [total,signed,Int.add_comm]
  | perm p _ ih => rw [←total_perm _ p,ih]
  | @cat x y s t _ _ _ _ ih jh =>
    rw [total_append,ih,jh]
    cases s <;> simp [tipWt] <;> omega

theorem signed_range (l : List Tile) : -mass l≤total signed l ∧ total signed l≤mass l := by
  induction l with
  | nil => decide
  | cons t l ih =>
    have h : -((t.len:Int)+1)≤signed t ∧ signed t≤(t.len:Int)+1 := by
      cases t with
      | plain k =>
        cases k with
        | bar s => cases s <;> simp [signed,tipWt,L,R,len,Raw.K.L,Raw.K.R,Raw.K.len] <;> omega
        | loop s c | tail s c =>
          cases s <;> cases c <;> simp [signed,tipWt,L,R,len,Raw.K.L,Raw.K.R,Raw.K.len] <;> omega
      | skew s => cases s <;> simp [signed,tipWt,L,R,len] <;> omega
      | across c => cases c <;> simp [signed,tipWt,L,R,len] <;> omega
    unfold mass at *
    rw [total,total]
    omega

theorem Circle.plain_only (h : Circle l) (p : regular l) (u : mass l≤4) :
    ∀ t ∈ l,∃ k,t=plain k := by
  obtain ⟨s,c,e⟩ := h
  have v : total signed l=0 := by
    rw [e.signed_total];cases s <;> cases c <;> simp [tipWt]
  intro t m
  have j := p _ m
  have b := List.perm_cons_erase m
  rw [total_perm _ b,total] at v
  rw [mass_perm b] at u
  have w := signed_range (l.erase t)
  unfold mass at u w
  rw [total] at u
  cases t with
  | plain q => exact ⟨_,rfl⟩
  | skew i k =>
    cases i <;> simp only [signed,tipWt,L,R,len,Bool.not_true,Bool.not_false,
      if_true,if_false,Bool.false_eq_true,Bool.true_eq_false] at v u w <;> omega
  | across i k =>
    match k with
    | 0 | 1 => simp [keep] at j
    | n+2 => simp only [len] at u w;omega

def project : Tile → Raw.K
  | plain k => k
  | skew s k => .bar s (k+1)
  | across c k => .loop true c k

theorem proj_mass (l : List Tile) : Raw.mass (l.map project)=mass l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e : (project i).len=i.len := by cases i <;> simp [project,Raw.K.len,len] <;> omega
    unfold Raw.mass mass at *
    rw [List.map_cons,total,total,e,ih]

theorem Trail.plain_case (h : Trail l a b) (p : ∀ t ∈ l,∃ k,t=plain k) :
    Raw.Trail (l.map project) a b := by
  induction h with
  | leaf k =>
    obtain ⟨i,rfl⟩ := p k (by simp)
    exact .leaf i
  | inv k =>
    obtain ⟨i,rfl⟩ := p k (by simp)
    exact .inv i
  | perm e _ ih => exact .perm (e.map _) (ih (fun k m => p _ (e.mem_iff.mp m)))
  | cat _ _ ih jh =>
    rw [List.map_append]
    exact .cat (ih (fun k m => p _ (List.mem_append_left _ m)))
      (jh (fun k m => p _ (List.mem_append_right _ m)))

def used (c : Coupon) := (Raw.used c).map plain
def takeOut (cs : List Coupon) := cs.flatMap used

theorem recognize (h : Circle l) (p : regular l) (u : mass l=2 ∨ mass l=4) :
    ∃ c,l.Perm (used c) := by
  have q := h.plain_only p (by omega)
  obtain ⟨s,c,t⟩ := h
  have v : Raw.Circle (l.map project) := ⟨_,_,t.plain_case q⟩
  obtain ⟨z,pe⟩ := Raw.match_short v (by rw [proj_mass]; exact u)
  have back : (l.map project).map plain=l := by
    rw [List.map_map]
    conv => rhs;rw [←List.map_id l]
    apply List.map_inj_left.mpr
    intro k m
    obtain ⟨i,rfl⟩ := q _ m
    rfl
  exact ⟨z,by rw [←back];exact pe.map _⟩

theorem lift_trail {t : List Raw.K} (p : Raw.Trail t a b) : Trail (t.map plain) a b := by
  induction p with
  | leaf k => exact .leaf (plain k)
  | inv k => exact .inv (plain k)
  | cat _ _ ih jh => rw [List.map_append];exact .cat ih jh
  | perm p _ ih => exact .perm (p.map _) ih

def namedShort (s : Short) := Score.short s.k (fours s)
def shortList (cs : List Coupon) := namedShort (Raw.tally cs)

theorem short_append (cs ds : List Coupon) :
    shortList (cs++ds)=shortList cs+shortList ds := by
  obtain ⟨u,v⟩ := Raw.add_tally cs ds
  apply Score.ext <;> simp [shortList,namedShort,Score.short,u,v]

theorem short_charge (c : Coupon) : Score.circle (mass (used c))=shortList [c] :=
  by cases c <;> decide

theorem trace_shorts (cs : List Coupon) : Trace (takeOut cs) (shortList cs) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    rw [show c::cs=[c]++cs by rfl,short_append,←short_charge,takeOut,List.flatMap_append]
    have e : takeOut [c]=used c := by simp [takeOut]
    change Trace (takeOut [c]++_) _
    rw [e]
    obtain ⟨s,i,h⟩ := Raw.Coupon_ring c
    exact .add (.ring ⟨_,_,lift_trail h⟩) ih

inductive Rem : List Tile → Int → Int → Prop where
  | nil : Rem [] 0 0
  | line {l a b} : Trail l (free a) (free b) → Rem l (ov a b) 0
  | ring {l} : Circle l → Rem l 0 1
  | add {l r i j u v} : Rem l i j → Rem r u v → Rem (l++r) (i+u) (j+v)
  | perm {l r : List Tile} {i j} : l.Perm r → Rem l i j → Rem r i j

theorem Trace.split (h : Trace l x) (p : regular l) :
    ∃ cs r i j, l.Perm (takeOut cs++r) ∧ Rem r i j ∧ x=shortList cs+.rest i j := by
  induction h with
  | nil => exact ⟨[],[],0,0,.refl _,.nil,rfl⟩
  | line tr => exact ⟨[],_,_,_,.refl _,.line tr,by rw [show shortList []=0 from rfl,Score.zero_add]⟩
  | @ring l t =>
    by_cases q : mass l=2 ∨ mass l=4
    · obtain ⟨c,u⟩ := recognize t p q
      exact ⟨[c],[],_,_,by simpa [takeOut] using u,.nil,
        by rw [mass_perm u,short_charge,show Score.rest 0 0=0 from rfl,Score.add_zero]⟩
    exact ⟨[],l,_,_,.refl _,.ring t,by
      rw [show shortList []=0 from rfl,Score.zero_add,Score.circle,if_neg (not_or.mp q).1,
        if_neg (not_or.mp q).2]⟩
  | perm e _ ih =>
    obtain ⟨_,_,_,_,u,v,w⟩ := ih (fun k h => p _ (e.mem_iff.mp h))
    exact ⟨_,_,_,_,e.symm.trans u,v,w⟩
  | add _ _ ih jh =>
    obtain ⟨cs,a,i,j,u,v,w⟩ := ih p.part.1
    obtain ⟨ds,b,n,m,t,f,g⟩ := jh p.part.2
    exact ⟨cs++ds,_,_,_,by rw [takeOut,List.flatMap_append];exact (u.append t).trans (Raw.regroup _ _ _ _),
      .add v f,by rw [w,g,short_append];apply Score.ext <;> simp [Score.rest] <;> omega⟩

/-- Charging all residual circles as long is an upper bound. Equality
certifies the exact profile, so no hidden short circle was consumed. -/
theorem Rem.real {i j : Int} (h : Rem l i j) :
    ∃ x, Trace l x ∧ x.charge≤i+2*j ∧ (x.charge=i+2*j → x=Score.rest i j) := by
  induction h with
  | nil => exact ⟨_,.nil,by decide,by intro;rfl⟩
  | line tr => exact ⟨_,.line tr,by simp [Score.charge,Score.rest],by intro;rfl⟩
  | @ring l tr =>
    refine ⟨_,.ring tr,?_,?_⟩
    · rw [Score.tariff];unfold value;repeat' split
      all_goals decide
    · rw [Score.tariff];unfold value Score.circle
      repeat' split
      all_goals first | decide | (intro;rfl)
  | perm pe _ ih =>
    obtain ⟨_,u,v,w⟩ := ih
    exact ⟨_,.perm pe u,v,w⟩
  | add _ _ ih jh =>
    obtain ⟨_,u,v,w⟩ := ih
    obtain ⟨_,f,g,k⟩ := jh
    refine ⟨_,.add u f,by rw [Score.add];omega,?_⟩
    rw [Score.add];intro h
    rw [w (by omega),k (by omega)]
    apply Score.ext <;> simp [Score.rest]
end Bicolor.Phase
