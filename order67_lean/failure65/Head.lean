import order67_lean.exterior41.Exterior41

/-! The row extension and the pivot-free head rule. W consists only of
supported vertices outside the prescription. Isolates need no heads. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41
open scoped Classical

/-- Choose the blue crossings out of each prescribed row. The three tests
are local to existing triangles. They make no assertion on absent edges. -/
structure Rows (K : Host) (X W : Set67) (c : Paint) (A : V → Set67) : Prop where
  hit : ∀ u i j, X u → W i → W j → K.adj u i → K.adj u j → K.adj i j →
    c i j = false → A u i ∨ A u j
  avoid : ∀ u i j, X u → W i → W j → K.adj u i → K.adj u j → K.adj i j →
    c i j = true → A u i → A u j → False
  disjoint : ∀ u v i, X u → X v → W i → K.adj u v → K.adj u i → K.adj v i →
    A u i → A v i → False

variable {K : Host} {X W : Set67}

/-- Colour all X edges blue and retain c on W. It suffices that W covers
the supported vertices outside X, so the same lemma accepts padding. -/
theorem blue_of_rows {c : Paint} {A : V → Set67}
    (tf : NoTriangle K X) (cover : ∀ i, support K i → ¬ X i → W i)
    (good : Good (cut K W) c) (rows : Rows K X W c A) : Blue K X := by
  let f : Paint := fun i j =>
    if X i then (if X j then true else decide (A i j))
    else if X j then decide (A j i) else c i j
  have sym (i j) : f i j = f j i := by
    by_cases hi : X i <;> by_cases hj : X j <;> simp [f,hi,hj,good.1 i j]
  let ok := fun i j k => ¬ (f i j = f j k ∧ f j k = f k i)
  have rot (i j k) (h : ok j k i) : ok i j k :=
    fun e => h ⟨e.2,(e.1.trans e.2).symm⟩
  have one (u i j) (a : X u) (b : ¬ X i) (d : ¬ X j)
      (ui : K.adj u i) (ij : K.adj i j) (ju : K.adj j u) : ok u i j := by
    have wi := cover i ⟨j,ij⟩ b
    have wj := cover j ⟨u,ju⟩ d
    rintro ⟨p,q⟩
    simp only [f,a,b,d,if_false,if_true] at p q
    cases h : c i j with
    | false =>
      rcases rows.hit u i j a wi wj ui (K.symm ju) ij h with ai | aj
      · exact Bool.noConfusion ((decide_eq_true ai).symm.trans (p.trans h))
      · exact Bool.noConfusion ((decide_eq_true aj).symm.trans (q.symm.trans h))
    | true =>
      exact rows.avoid u i j a wi wj ui (K.symm ju) ij h
        (of_decide_eq_true (p.trans h)) (of_decide_eq_true (q.symm.trans h))
  have two (u v i) (a : X u) (b : X v) (d : ¬ X i)
      (uv : K.adj u v) (vi : K.adj v i) (iu : K.adj i u) : ok u v i := by
    rintro ⟨p,q⟩
    simp only [f,a,b,d,if_false,if_true] at p q
    exact rows.disjoint u v i a b (cover i ⟨u,iu⟩ d) uv (K.symm iu) vi
      (of_decide_eq_true (p.trans q).symm) (of_decide_eq_true p.symm)
  refine ⟨f,⟨sym,?_⟩,fun i j a b _ => by simp [f,a,b]⟩
  intro i j k ij jk ki
  change ok i j k
  by_cases a : X i <;> by_cases b : X j <;> by_cases d : X k
  · exact (tf i j k a b d ⟨ij,jk,ki⟩).elim
  · exact two i j k a b d ij jk ki
  · exact rot _ _ _ (rot _ _ _ (two k i j d a b ki ij jk))
  · exact one i j k a b d ij jk ki
  · exact rot _ _ _ (two j k i b d a jk ki ij)
  · exact rot _ _ _ (one j k i b d a jk ki ij)
  · exact rot _ _ _ (rot _ _ _ (one k i j d a b ki ij jk))
  · have wi := cover i ⟨j,ij⟩ a
    have wj := cover j ⟨k,jk⟩ b
    have wk := cover k ⟨i,ki⟩ d
    simpa only [ok,f,a,b,d,if_false] using
      good.2 i j k ⟨ij,wi,wj⟩ ⟨jk,wj,wk⟩ ⟨ki,wk,wi⟩

/-- A vertex without a head points to itself. A real edge is red iff
one endpoint points to the other. -/
def headPaint (p : V → V) : Paint := fun i j => decide (p i ≠ j ∧ p j ≠ i)

/-- The eleven-position census criterion of Round 4, Sparse.md.
The conflict test depends only on the induced graph inside W. -/
structure HeadChoice (K : Host) (W : Set67) (p : V → V) : Prop where
  valid : ∀ i, W i → p i ≠ i → W (p i) ∧ K.adj i (p i)
  good : Good (cut K W) (headPaint p)
  triangle : ∀ i j, W i → W j → K.adj i j → headPaint p i j = true →
    p i ≠ i → p j ≠ j → ¬ NoTriangle K (fun t => t = i ∨ t = j ∨ t = p i ∨ t = p j)

def HasHeads (K : Host) (W : Set67) : Prop := ∃ p, HeadChoice K W p

/-- A crossing is blue exactly when the outside endpoint has a head
adjacent to the row. Every conflict would put a triangle in a link. -/
theorem HeadChoice.rows {p : V → V} (heads : HeadChoice K W p)
    (h4 : K4Free K) (X : Set67) :
    Rows K X W (headPaint p) (fun u i => p i ≠ i ∧ K.adj u (p i)) := by
  constructor
  · intro u i j _ _ _ ui uj ij red
    by_cases h : p i = j
    · exact .inl ⟨fun e => K.loopless i (h.symm.trans e ▸ ij),h.symm ▸ uj⟩
    have e : p j = i := Classical.byContradiction fun n =>
      Bool.noConfusion (red.symm.trans (decide_eq_true (show p i ≠ j ∧ p j ≠ i from ⟨h,n⟩)))
    exact .inr ⟨fun d => K.loopless j (e.symm.trans d ▸ ij),e.symm ▸ ui⟩
  · rintro u i j _ wi wj ui uj ij blue ⟨ai,upi⟩ ⟨aj,upj⟩
    apply heads.triangle i j wi wj ij blue ai aj
    have sees : ∀ t, t = i ∨ t = j ∨ t = p i ∨ t = p j → K.adj u t := by
      rintro t (rfl|rfl|rfl|rfl) <;> assumption
    exact fun x y z a b d => h4 u x y z (sees x a) (sees y b) (sees z d)
  · rintro u v i _ _ wi uv ui vi ⟨ai,upi⟩ ⟨_,vpi⟩
    exact h4 i u v (p i) (K.symm ui) (K.symm vi) (heads.valid i wi ai).2
      ⟨uv,vpi,K.symm upi⟩

theorem blue_of_heads (h4 : K4Free K) (tf : NoTriangle K X)
    (heads : HasHeads K (fun i => support K i ∧ ¬ X i)) : Blue K X := by
  obtain ⟨_,p⟩ := heads
  exact blue_of_rows tf (fun _ s n => ⟨s,n⟩) p.good (p.rows h4 X)

end Erdos151.Order67.Failure
