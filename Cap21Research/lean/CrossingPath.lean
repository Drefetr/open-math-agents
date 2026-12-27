import CrossingShape

namespace Erdos151.Adaptive.Component.Five
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n : ℕ} {Q G : SimpleGraph (Fin n)} {x a b c d e i j v w : Fin n}
  {L R K : Finset (Fin n)}

/-- Starting at a crossing cb with xc absent, the two third vertices
    must lie on opposite sides, since neither c nor b can have three
    crossing neighbours. -/
theorem Split.middle (s : Split Q x L R) (cl : c ∈ L) (br : b ∈ R) (cb : Q.Adj c b)
    (cold : ¬ Q.Adj x c) :
    ∃ a d, a ∈ L ∧ d ∈ R ∧ Q.Adj c a ∧ Q.Adj b a ∧ Q.Adj c d ∧ Q.Adj b d := by
  obtain ⟨u,v,uv,cu,bu,cv,bv⟩ := thirds s.minimal cb
  rcases s.cover u with rfl|ul|ur <;> rcases s.cover v with rfl|vl|vr
  all_goals try exact (cold cu.symm).elim
  all_goals try exact (cold cv.symm).elim
  · exact (s.swap.no_three br cl ul vl cb.symm bu bv cu.ne cv.ne uv).elim
  · exact ⟨u,v,ul,vr,cu,bu,cv,bv⟩
  · exact ⟨v,u,vl,ur,cv,bv,cu,bu⟩
  · exact (s.no_three cl br ur vr cb cu cv bu.ne bv.ne uv).elim

structure Chain (Q : SimpleGraph (Fin n)) (x a b c d e : Fin n)
    (L R : Finset (Fin n)) : Prop extends Split Q x L R where
  al : a ∈ L
  cl : c ∈ L
  el : e ∈ L
  br : b ∈ R
  dr : d ∈ R
  ae : a ≠ e
  ab : Q.Adj a b
  cb : Q.Adj c b
  cd : Q.Adj c d
  ed : Q.Adj e d
  ca : Q.Adj c a
  ce : Q.Adj c e
  bd : Q.Adj b d
  cold : ¬ Q.Adj x c
  onlyEdges : ∀ ⦃i j⦄, (i,j) ∈ edges Q L R →
    (i = a ∧ j = b) ∨ (i = c ∧ j = b) ∨ (i = c ∧ j = d) ∨ (i = e ∧ j = d)

theorem Split.path (s : Split Q x L R) (cl : c ∈ L) (br : b ∈ R) (cb : Q.Adj c b)
    (cold : ¬ Q.Adj x c) : ∃ a d e, Chain Q x a b c d e L R := by
  obtain ⟨a,d,al,dr,ca,ba,cd,bd⟩ := s.middle cl br cb cold
  obtain ⟨e,_,el,_,ce,de,_⟩ := s.middle cl dr cd cold
  have ae : a ≠ e := by
    rintro rfl
    exact graphCliqueFour_false s.free cb ca cd ba de.symm bd.symm
  refine ⟨a,d,e,s,al,cl,el,br,dr,ae,ba.symm,cb,cd,de.symm,ca,ce,bd,cold,?_⟩
  intro i j h
  have f := exhaust s.few (edge.mpr ⟨al,br,ba.symm⟩) (edge.mpr ⟨cl,br,cb⟩)
    (edge.mpr ⟨cl,dr,cd⟩) (edge.mpr ⟨el,dr,de.symm⟩)
    (by simp [ca.ne.symm]) (by simp [bd.ne]) (by simp [bd.ne])
    (by simp [bd.ne]) (by simp [bd.ne]) (by simp [ce.ne]) h
  simpa only [Prod.mk.injEq] using f

/-- If every crossing endpoint saw x, the triangle avoiding x on
    any crossing would give a K₄. Either orientation of the cut can
    be used to place the missing adjacency in the centre. -/
theorem classify (s : Split Q x L R) :
    (∃ a b c d e, Chain Q x a b c d e L R) ∨
    (∃ a b c d e, Chain Q x a b c d e R L) := by
  by_cases left : ∃ i j, (i,j) ∈ edges Q L R ∧ ¬ Q.Adj x i
  · obtain ⟨i,j,h,cold⟩ := left
    obtain ⟨il,jr,ij⟩ := edge.mp h
    obtain ⟨a,d,e,p⟩ := s.path il jr ij cold
    exact .inl ⟨a,j,i,d,e,p⟩
  by_cases right : ∃ i j, (i,j) ∈ edges Q L R ∧ ¬ Q.Adj x j
  · obtain ⟨i,j,h,cold⟩ := right
    obtain ⟨il,jr,ij⟩ := edge.mp h
    obtain ⟨a,d,e,p⟩ := s.swap.path jr il ij.symm cold
    exact .inr ⟨a,i,j,d,e,p⟩
  push Not at left right
  obtain ⟨i,j,h,_⟩ := s.left x
  obtain ⟨il,jr,ij⟩ := edge.mp h
  obtain ⟨u,v,uv,iu,ju,iv,jv⟩ := thirds s.minimal ij
  have unique (z) (iz : Q.Adj i z) (jz : Q.Adj j z) : z = x := by
    rcases s.cover z with eq|zl|zr
    · exact eq
    · exact (graphCliqueFour_false s.free (left i j h) (right i j h)
        (left z j (edge.mpr ⟨zl,jr,jz.symm⟩)) ij jz iz.symm).elim
    · exact (graphCliqueFour_false s.free (left i j h) (right i j h)
        (right i z (edge.mpr ⟨il,zr,iz⟩)) ij jz iz.symm).elim
  exact (uv ((unique u iu ju).trans (unique v iv jv).symm)).elim

#print axioms classify
end
end Erdos151.Adaptive.Component.Five
