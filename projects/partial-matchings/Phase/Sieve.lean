import Phase.Filter

/-! A receipt distinguishes a directly closed singleton from a missed
chain. The only rebate is an entire square made of two missed units. -/
namespace Bicolor.Phase
open Routing Raw.Tip
open Raw (Tip S G P F D U E Parts Sew path post joint tag solid agrees
  sym fee ring ga gc d0 zd da dc db dw dp dex dcancel expandOpen tag_hit cancel)
set_option maxHeartbeats 1800000

open Tile Edits
open Raw (ov tiny fours)


variable {l r : List Tile} {x y : Score} {a b j : Int}

def singletonCorrection (l : List Tile) : Int :=
  if s1 l=2 ∧ s3 l=0 then 1 else 0

inductive Misses : List Tile → Score → Int → Int → Int → Prop where
  | nil : Misses [] 0 0 0 0
  | line {l c d} : Trail l (free c) (free d) →
      Misses l (.rest (ov c d) 0) (s1 l) (s3 l) 0
  | solo {l} : Circle l → clean l=[] → s1 l+s3 l=1 →
      Misses l (.circle (mass l)) 0 0 0
  | whole {l} : Circle l → clean l=[] → 2≤s1 l+s3 l →
      Misses l (.circle (mass l)) (s1 l) (s3 l) (singletonCorrection l)
  | other {l} : Circle l → clean l≠[] →
      Misses l (.circle (mass l)) (s1 l) (s3 l) 0
  | add {l r x y a b c d j k} :
      Misses l x a b j → Misses r y c d k → Misses (l++r) (x+y) (a+c) (b+d) (j+k)
  | perm {l r : List Tile} {x a b j} :
      l.Perm r → Misses l x a b j → Misses r x a b j

theorem Trail.positive {u v} (p : Trail l u v) : 0<mass l := by
  induction p with
  | leaf | inv => simp [mass,total]
  | cat _ _ ih jh => rw [mass_cat];omega
  | perm p _ ih => rw [←mass_perm p]; exact ih
theorem Circle.positive (p : Circle l) : 0<mass l := by
  obtain ⟨_,_,t⟩ := p
  exact t.positive

def missing : Tip → Bool | pin _ c => c | free c => !c

theorem Trail.length_parity {u v} (p : Trail l u v) :
    mass l%2 = if missing u=missing v then 0 else 1 := by
  induction p with
  | leaf k | inv k =>
    cases k with
    | plain k =>
      cases k with
      | bar => simp [mass,total,L,R,len,Raw.K.L,Raw.K.R,Raw.K.len,missing] <;> omega
      | loop _ c => cases c <;> simp [mass,total,L,R,len,Raw.K.L,Raw.K.R,Raw.K.len,missing] <;> omega
      | tail _ c n =>
        cases c <;> by_cases e : n%2=0 <;>
          simp [mass,total,L,R,len,Raw.K.L,Raw.K.R,Raw.K.len,missing,Raw.shade,e] <;> omega
    | skew | across => simp [mass,total,L,R,len,missing] <;> omega
  | @cat a b s c _ _ _ _ ih jh =>
    rw [mass_cat]
    change mass _%2 = if missing a=c then 0 else 1 at ih
    change mass _%2 = if c=missing b then 0 else 1 at jh
    cases e : missing a <;> cases t : missing b <;> cases c <;>
      simp [e,t] at ih jh ⊢ <;> omega
  | perm p _ ih => rw [←mass_perm p];exact ih

theorem Circle.even (p : Circle l) : mass l%2=0 := by
  obtain ⟨_,_,t⟩ := p
  simpa [missing] using t.length_parity

theorem Trace.misses (p : Trace l x) : ∃ a b j, Misses l x a b j := by
  induction p with
  | nil => exact ⟨_,_,_,.nil⟩
  | line tr => exact ⟨_,_,_,.line tr⟩
  | @ring l t =>
    by_cases e : clean l=[]
    · have h := all_mass l
      have v := t.positive
      have w : mass (clean l)=0 := by rw [e];rfl
      by_cases q : s1 l+s3 l=1
      · exact ⟨_,_,_,.solo t e q⟩
      · exact ⟨_,_,_,.whole t e (by omega)⟩
    · exact ⟨_,_,_,.other t e⟩
  | add _ _ ih jh =>
    obtain ⟨_,_,_,u⟩ := ih
    obtain ⟨_,_,_,v⟩ := jh
    exact ⟨_,_,_,.add u v⟩
  | perm pe _ ih =>
    obtain ⟨_,_,_,u⟩ := ih
    exact ⟨_,_,_,.perm pe u⟩

theorem Misses.sign (h : Misses l x a b j) :
    0≤a ∧ 0≤b ∧ 0≤j ∧ 2*j≤a := by
  induction h with
  | nil | solo => decide
  | @line t | @other t => have := all_mass t;omega
  | @whole t =>
    have := all_mass t
    unfold singletonCorrection;split <;> omega
  | add _ _ ih jh => omega
  | perm _ _ ih => exact ih

theorem Misses.sieve (h : Misses l x a b j) :
    ∃ y, Trace (clean l) y ∧
      (direct l+y).charge+6*a+2*b-2*j≤x.charge ∧ (a+b=0 → x=direct l+y) := by
  induction h with
  | nil => exact ⟨_,.nil,by decide,by intro; rfl⟩
  | @line l c d tr =>
    have u := all_mass l
    rcases tr.prune with t | ⟨_,_,_,e,_⟩
    · refine ⟨_,.line t,?_,?_⟩
      · rw [Score.add]
        unfold direct Score.short Score.charge
        simp;omega
      · intro e
        have w : direct l=0 := by
          rw [direct,show s1 l=0 by omega,show s3 l=0 by omega];rfl
        rw [w,Score.zero_add]
    · cases e
  | @solo l c e h =>
    have w := all_mass l
    have n : mass (clean l)=0 := by rw [e];rfl
    have q : Score.circle (mass l)=direct l := by
      by_cases z : s1 l=1
      · rw [direct,z,show s3 l=0 by omega,show mass l=2 by omega];rfl
      · rw [direct,show s1 l=0 by omega,show s3 l=1 by omega,show mass l=4 by omega];rfl
    refine ⟨0,by rw [e];exact .nil,?_,?_⟩
    · rw [q,Score.add_zero];omega
    · rw [q,Score.add_zero];simp
  | @whole l c e h =>
    have w := all_mass l
    have n : mass (clean l)=0 := by rw [e];rfl
    refine ⟨0,by rw [e];exact .nil,?_,by intro;omega⟩
    rw [Score.add_zero,Score.tariff]
    simp only [direct,Score.charge,Score.short,value,singletonCorrection]
    repeat' split
    all_goals omega
  | @other l c e =>
    have w := all_mass l
    have k : Circle (clean l) := by
      obtain ⟨i,t,p⟩ := c
      exact ⟨i,t,p.prune.resolve_right (fun h => e h.1)⟩
    have gap := k.positive
    refine ⟨_,.ring k,?_,?_⟩
    · rw [Score.add,Score.tariff,Score.tariff]
      have parity := k.even
      unfold value
      simp only [direct,Score.charge,Score.short]
      repeat' split
      all_goals omega
    · intro h
      have n : direct l=0 := by
        rw [direct,show s1 l=0 by omega,show s3 l=0 by omega];rfl
      rw [n,Score.zero_add,show mass l=mass (clean l) by omega]
  | @add l r x y a b c d j k p q ih jh =>
    obtain ⟨u,f,m,t⟩ := ih
    obtain ⟨v,g,n,s⟩ := jh
    have z := p.sign
    have w := q.sign
    refine ⟨u+v,by rw [clean,List.filter_append];exact .add f g,?_,?_⟩
    · rw [direct_add,Score.add,Score.add,Score.add,Score.add]
      rw [Score.add] at m n
      omega
    · intro h
      rw [t (by omega),s (by omega),direct_add]
      apply Score.ext <;> simp <;> omega
  | perm pe _ ih =>
    obtain ⟨v,f,m,t⟩ := ih
    exact ⟨v,.perm (clean_perm pe) f,by rw [←direct_perm pe];exact m,
      by rw [←direct_perm pe];exact t⟩

theorem Misses.extract (h : Misses l x a b j) :
    ∃ y, Trace (clean l) y ∧ Trace l (direct l+y) ∧
      (direct l+y).charge+5*a+2*b≤x.charge ∧
      (x.charge=(direct l+y).charge ↔ a+b=0) ∧
      (a+b=0 → x=direct l+y) := by
  obtain ⟨y,z,u,k⟩ := h.sieve
  have v := h.sign
  exact ⟨_,z,restore z,by omega,⟨by intro;omega,fun e => congrArg Score.charge (k e)⟩,k⟩

end Bicolor.Phase
