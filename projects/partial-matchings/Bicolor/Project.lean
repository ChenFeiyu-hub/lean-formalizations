import Bicolor.Assign
namespace Bicolor.Raw
open Tip Routing
set_option maxHeartbeats 1400000

def first (a : Arc) := match a.src with
  | some (c,s) => pin s c
  | none => free a.first.2
def last (a : Arc) := match a.dst with
  | some (c,s) => pin (!s) c
  | none => free a.last.2

def forward : K → Bool | .tail .. => false | _ => true
theorem heads (k : K) : first (orient (req k) (forward k))=k.L ∧
    last (orient (req k) (forward k))=k.R ∧
    first (orient (req k) (!forward k))=k.R ∧ last (orient (req k) (!forward k))=k.L := by
  cases k <;> simp [first,last,orient,forward,req,bridgeArc,loopArc,tailArc,K.L,K.R]
theorem ok (m : M) (b) : (orient m b).ok := by
  rcases m with ⟨s,k⟩
  cases k <;> cases b <;> simp [orient,Arc.ok,loopArc,bridgeArc,tailArc,Hue.has,paint,Hue.r,Hue.b]
  all_goals split <;> simp_all [Hue.r,Hue.b]

theorem join_first {x y : Arc} : first (x.join y)=first x := rfl
theorem join_last {x y : Arc} : last (x.join y)=last y := rfl
theorem exposed_left {x : Arc} {s c} (h : first x=pin s c) : x.src=some (c,s) := by
  unfold first at h
  split at h <;> cases h
  assumption
theorem exposed_right {x : Arc} {s c} (h : last x=pin s c) : x.dst=some (c,!s) := by
  unfold last at h
  split at h <;> cases h
  simp_all

/-- Contractions before the final cap. -/
inductive Steps : List Arc → List Arc → Prop where
  | perm {l r : List Arc} : l.Perm r → Steps l r
  | go {x y t} (p) : x.dst=some p → y.src=some p → x.hue.meet y.hue=true →
      Steps (x::y::t) (x.join y::t)
  | seq {l r t} : Steps l r → Steps r t → Steps l t

variable {a b d e : List Arc}
theorem Steps.frame (p : Steps a b) (t : List Arc) : Steps (a++t) (b++t) := by
  induction p with
  | perm h => exact .perm (h.append_right _)
  | go p h k m => exact .go p h k m
  | seq _ _ l r => exact .seq l r

theorem Steps.add (p : Steps a b) (q : Steps d e) : Steps (a++d) (b++e) :=
  (p.frame d).seq ((Steps.perm List.perm_append_comm).seq
    ((q.frame b).seq (.perm List.perm_append_comm)))

theorem Steps.close (p : Steps a b) (s : Thread b d) : ∃ t, Thread a t ∧ t.Perm d := by
  induction p generalizing d with
  | perm h =>
    cases s with
    | stop w => exact ⟨_,.stop (fun _ v => w _ (h.mem_iff.mp v)),h⟩
    | join p perm k m q next => exact ⟨_,.join p (h.trans perm) k m q next,.refl _⟩
  | go p h k m => exact ⟨_,.join p (.refl _) h k m s,.refl _⟩
  | seq _ _ ih jh =>
    obtain ⟨t,u,v⟩ := jh s
    obtain ⟨r,h,k⟩ := ih u
    exact ⟨_,h,k.trans v⟩

theorem Trail.contract {l x y} (p : Trail l x y) :
    ∃ a u, Assign (l.map req) a ∧ Steps a [u] ∧ first u=x ∧ last u=y ∧ u.ok := by
  induction p with
  | leaf k => exact ⟨_,_,Assign.one _ _,.perm (.refl _),(heads k).1,(heads k).2.1,ok _ _⟩
  | inv k => exact ⟨_,_,Assign.one _ _,.perm (.refl _),(heads k).2.2.1,(heads k).2.2.2,ok _ _⟩
  | perm pe _ ih =>
    obtain ⟨a,u,v,t,m,n,w⟩ := ih
    exact ⟨_,_,v.perm (pe.map _) (.refl _),t,m,n,w⟩
  | @cat x y s c l r _ _ ih jh =>
    obtain ⟨a,u,v,t,m,n,w⟩ := ih
    obtain ⟨b,z,g,q,f,k,h⟩ := jh
    have e := exposed_right n
    have j := exposed_left f
    have hu := w.2 _ e
    have hz := h.1 _ j
    have meet : u.hue.meet z.hue=true := by
      cases c <;> simp [Hue.has] at hu hz <;> simp [Hue.meet,hu,hz]
    rw [List.map_append]
    exact ⟨_,_,v.append g,(t.add q).seq (.go _ e j meet),m,k,Arc.ok_join w h⟩

theorem Rem.contract {l i j} (p : Rem l i j) :
    ∃ a t, Assign (l.map req) a ∧ Steps a t ∧ Done t ∧ total odd t=i ∧
      cost (t.map Arc.mark)=j := by
  induction p with
  | nil => exact ⟨[],[],.nil,.perm (.refl _),by simp [Done],rfl,rfl⟩
  | path h =>
    obtain ⟨a,u,v,t,m,n,_⟩ := h.contract
    unfold first at m
    unfold last at n
    split at m <;> cases m
    split at n <;> cases n
    rename_i hs _ hd
    exact ⟨_,_,v,t,by simp [Done,hs,hd],by simp [odd,total,ov,hs,hd],
      by simp [cost,Arc.mark,hs,hd]⟩
  | ring h =>
    obtain ⟨s,c,h⟩ := h
    obtain ⟨a,u,v,t,m,n,_⟩ := h.contract
    have e := exposed_left m
    have k := exposed_right n
    rw [Bool.not_not] at k
    exact ⟨_,_,v,t,by simp [Done,e,k],by simp [total,odd,e],by simp [cost,Arc.mark,e,k]⟩
  | add _ _ ih jh =>
    obtain ⟨a,t,u,v,w,z,e⟩ := ih
    obtain ⟨b,r,k,h,p,d,f⟩ := jh
    rw [List.map_append]
    refine ⟨_,_,u.append k,v.add h,?_,by rw [total_append,z,d],?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with l|l
      · exact w x l
      · exact p x l
    · have ca (a b : List Mark) : cost (a++b)=cost a+cost b := by
        induction a <;> simp [cost, *,Int.add_assoc]
      rw [List.map_append,ca,e,f]

theorem Rem.project {l r x cs i j} (p : Rem r i j) (f : From x l)
    (q : l.Perm (cs.flatMap used++r)) :
    ∃ w : Wiring x (tally cs), w.u=i ∧ w.L=j := by
  obtain ⟨a,t,u,v,k,e,h⟩ := p.contract
  have z := u.perm (residual f q) (.refl _)
  obtain ⟨_,_,pe,g,b⟩ := z.split
  obtain ⟨d,hd⟩ := g.toSite
  obtain ⟨r,hr⟩ := b.toSite
  have eq : a.Perm ((tally cs).pool x d r) := pe.trans (hd.append hr)
  obtain ⟨w,pw,hw⟩ := ((Steps.perm eq.symm).seq v).close (.stop k)
  refine ⟨⟨d,r,w,w.map Arc.mark,pw,.stop _⟩,?_,?_⟩
  · exact (total_perm odd hw).trans e
  · exact (cost_perm (hw.map _)).trans h
end Bicolor.Raw
