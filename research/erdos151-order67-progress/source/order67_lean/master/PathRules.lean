import order67_lean.master.PathLabelling

/-! Transport simultaneous head choices from the seven-slot census.
An inactive slot cannot be incident to a chosen arc. -/
namespace Erdos151.Order67.Master.Heads
open Reduction Exterior41 PathRank
open scoped Classical
variable {H : Host} {w t z : V} {p : Nat} {W : Set67}

def arc (a : Numbered H W t z) (p : Nat) (x y : V) : Prop :=
  ∃ i j, a.graph.adj i j ∧ head p i = j ∧ a.f i = x ∧ a.f j = y

theorem agreement (a : Numbered H W t z) (p : Nat) {i j : I}
    (e : a.graph.adj i j) : arc a p (a.f i) (a.f j) ↔ head p i = j := by
  constructor
  · rintro ⟨u,v,uv,h,r,s⟩
    obtain rfl := a.inj i u e.1 uv.1 r.symm
    obtain rfl := a.inj j v e.2.1 uv.2.1 s.symm
    exact h
  exact fun h => ⟨_,_,e,h,rfl,rfl⟩

theorem colour (a : Numbered H W t z) (p : Nat) {i j : I}
    (e : a.graph.adj i j) :
    headColour (arc a p) (a.f i) (a.f j) = !picked p i j := by
  rw [Bool.eq_iff_iff,Bool.not_eq_true']
  simp [headColour,agreement a p e,agreement a p (a.graph.symm e),picked]

private theorem liftEdge {i j : V} (off : ¬ H.adj w j) (e : H.adj i j) (hi : ¬ H.adj w i) :
    residual H w i := ⟨⟨j,e⟩,fun eq => off (eq ▸ e),hi⟩

theorem rules (a : Numbered H (residual H w) t z) (h : Valid a.graph p) :
    HeadRules H (H.adj w) (arc a p) := by
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  · rintro _ _ ⟨i,j,e,_,rfl,rfl⟩
    exact e.2.2
  · rintro _ _ _ ⟨i,j,e,r,rfl,rfl⟩ ⟨u,v,uv,s,eq,rfl⟩
    obtain rfl := a.inj u i uv.1 e.1 eq
    exact congrArg a.f (r.symm.trans s)
  · intro x y
    simp only [headColour,or_comm]
  · rintro x y z xy yz zx ⟨r,s⟩
    obtain ⟨i,si,rfl⟩ := a.onto x (liftEdge xy.2.2 xy.1 xy.2.1)
    obtain ⟨j,sj,rfl⟩ := a.onto y (liftEdge yz.2.2 yz.1 yz.2.1)
    obtain ⟨k,sk,rfl⟩ := a.onto z (liftEdge zx.2.2 zx.1 zx.2.1)
    have tr : Tri a.graph i j k :=
      ⟨⟨si,sj,xy.1⟩,⟨sj,sk,yz.1⟩,⟨sk,si,zx.1⟩⟩
    rw [colour a p tr.1,colour a p tr.2.1] at r
    rw [colour a p tr.2.1,colour a p tr.2.2] at s
    exact h.tri i j k tr ⟨by simpa using r,by simpa using s⟩
  · rintro _ _ _ _ _ _ ij blue ⟨i,u,iu,rfl,rfl,rfl⟩ ⟨j,v,jv,rfl,rfl,rfl⟩ tf
    have adj : a.graph.adj i j := ⟨iu.1,jv.1,ij⟩
    rw [colour a p adj,Bool.not_eq_true'] at blue
    rcases h.arc i j adj blue iu jv with e|e
    · exact tf _ _ _ (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inr rfl)))
        ⟨ij,jv.2.2,H.symm e.2.2⟩
    exact tf _ _ _ (.inl rfl) (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))
      ⟨ij,e.2.2,H.symm iu.2.2⟩


theorem nohead (k : K4Free H) (small : count (residual H w) ≤ 7)
    (o : residual H w t) : ∃ h, HeadRules H (H.adj w) h ∧ ∀ i, ¬ h t i := by
  obtain ⟨a⟩ := labels (H := H) small o o (fun e => (e rfl).elim)
  obtain ⟨p,e,h⟩ := recipe k a (fun n => (n rfl).elim)
  simp at e
  refine ⟨_,rules a h,?_⟩
  rintro _ ⟨i,j,ij,eq,t',_⟩
  obtain rfl := a.inj i 0 ij.1 a.start.1 (t'.trans a.start.2.symm)
  exact a.graph.loopless _ (eq ▸ e ▸ ij)

theorem force (k : K4Free H) (small : count (residual H w) ≤ 7)
    (o : residual H w t) (r : residual H w z) (tz : H.adj t z) :
    ∃ h, HeadRules H (H.adj w) h ∧ h t z := by
  obtain ⟨a⟩ := labels small o r (fun _ => tz)
  obtain ⟨p,e,h⟩ := recipe k a (fun _ => tz)
  have ne : z ≠ t := fun n => H.loopless _ (n ▸ tz)
  rw [if_pos ne] at e
  have adj : H.adj (a.f 0) (a.f 1) := by rw [a.start.2,(a.dest ne).2]; exact tz
  exact ⟨_,rules a h,0,1,⟨a.start.1,(a.dest ne).1,adj⟩,e,a.start.2,(a.dest ne).2⟩

end Erdos151.Order67.Master.Heads
