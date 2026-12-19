import Phase.Packets

/-! The factor H in the labelled optimum count. Every bin has its
own independent numbering. In particular the lists of available zero
bridges depend on the concrete common edges already chosen. -/
namespace Bicolor.Phase.Selection
open Incidence
set_option maxHeartbeats 1700000

/-- A bijection of the two ends of a pair of unit loops is determined
by the image of the first end. -/
theorem two_ways (f : Bool → Bool) :
    (∀i j,f i=f j → i=j) ↔ ∃ b, (∀i,f i=(i != b)) ∧ ∀c,(∀i,f i=(i != c)) → c=b := by
  constructor
  · intro h
    have r : f false≠f true := fun m => Bool.false_ne_true (h _ _ m)
    refine ⟨f false,?_,?_⟩
    · intro i;cases i <;> cases a : f false <;> cases b : f true <;> simp_all
    · intro c k;simpa using (k false).symm
  · rintro ⟨b,k,_⟩ i j h
    rw [k,k] at h
    cases i <;> cases j <;> cases b <;> simp_all

def choices (x y k : Nat) := selects (List.range x) (List.range y) k
def binary (x y k : Nat) := signed (List.range x) (List.range y) k

abbrev LongPairs := Packet × Packet
abbrev Bridges := Packet × LongPairs
abbrev Config := Bridges × Signed × Signed

def pair_twos (x : Book) (s : Short) (z : Packet) (j : LongPairs) :=
  selects (List.range x.f.w) (unused (List.range x.g.z) z.2) s.f2.toNat j.1 ∧
  selects (List.range x.g.w) (unused (List.range x.f.z) z.1) s.g2.toNat j.2

def bridge_config (x : Book) (s : Short) (w : Bridges) :=
  choices x.f.z x.g.z s.k.toNat w.1 ∧ pair_twos x s w.1 w.2

def config (x : Book) (s : Short) (p : Config) :=
  bridge_config x s p.1 ∧
  binary x.f.r1 x.g.r1 s.hr.toNat p.2.1 ∧
  binary x.f.b1 x.g.b1 s.hb.toNat p.2.2

def J2 (x : Book) (s : Short) :=
  J x.f.w (x.g.z-s.k.toNat) s.f2.toNat*J x.g.w (x.f.z-s.k.toNat) s.g2.toNat

def H (x : Book) (s : Short) :=
  J x.f.z x.g.z s.k.toNat*J2 x s*
    ((2^s.hr.toNat*J x.f.r1 x.g.r1 s.hr.toNat)*
     (2^s.hb.toNat*J x.f.b1 x.g.b1 s.hb.toNat))

theorem H2 (x : Book) (s : Short) {z : Packet}
    (h : choices x.f.z x.g.z s.k.toNat z) : Count (pair_twos x s z) (J2 x s) := by
  obtain ⟨f,g,a,b,_,_⟩ := selects.remainder h List.nodup_range List.nodup_range
  have p := (partial_count (List.nodup_range (n:=x.f.w)) g s.f2.toNat).times
    (partial_count (List.nodup_range (n:=x.g.w)) f s.g2.toNat)
  rw [a,b,List.length_range,List.length_range,List.length_range,List.length_range] at p
  exact p

theorem H_bridges (x : Book) (s : Short) :
    Count (bridge_config x s) (J x.f.z x.g.z s.k.toNat*J2 x s) := by
  have k := partial_count (List.nodup_range (n:=x.f.z)) (List.nodup_range (n:=x.g.z)) s.k.toNat
  rw [List.length_range,List.length_range] at k
  exact k.dependent (T:=pair_twos x s) (fun _ h => H2 x s h)

theorem H_units (x y k : Nat) : Count (binary x y k) ((2:Int)^k*J x y k) := by
  have t := signed_count (List.nodup_range (n:=x)) (List.nodup_range (n:=y)) k
  rw [List.length_range,List.length_range] at t;exact t

theorem labelled_shorts (x : Book) (s : Short) : Count (config x s) (H x s) :=
  (H_bridges x s).times ((H_units _ _ _).times (H_units _ _ _))

def equal_sets (p q : Config) :=
  (∀z,z∈rows p.1.1 ↔ z∈rows q.1.1) ∧
  (∀z,z∈rows p.1.2.1 ↔ z∈rows q.1.2.1) ∧
  (∀z,z∈rows p.1.2.2 ↔ z∈rows q.1.2.2) ∧
  (∀z,z∈coloured p.2.1 ↔ z∈coloured q.2.1) ∧
  (∀z,z∈coloured p.2.2 ↔ z∈coloured q.2.2)

theorem distinct_labels {x : Book} {s : Short} {p q : Config}
    (u : config x s p) (v : config x s q) (h : equal_sets p q) : p=q := by
  obtain ⟨a,b,c,d,e⟩ := h
  have z := plain_unique List.nodup_range u.1.1 v.1.1 a
  have r := v.1.2
  rw [←z] at r
  exact Prod.ext (Prod.ext z (Prod.ext
    (plain_unique List.nodup_range u.1.2.1 r.1 b)
    (plain_unique List.nodup_range u.1.2.2 r.2 c))) (Prod.ext
    (signed_unique List.nodup_range u.2.1 v.2.1 d)
    (signed_unique List.nodup_range u.2.2 v.2.2 e))

theorem listed {x : Book} {s : Short} (h : Listed x s) :
    s.p=0 ∧ Count (config x s) (H x s) := by
  refine ⟨?_,labelled_shorts _ _⟩
  rcases h with ⟨_,_,_,rfl⟩|⟨_,rfl⟩ <;> rfl

end Bicolor.Phase.Selection
