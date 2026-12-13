import Order67Generalisation14LowRamseyCore

/-! A deleted edge must be blocked in both colours by distinct witnesses. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph RootedColoring
open scoped Classical

theorem two_triangles_of_minimal {n : Nat} (Q : SimpleGraph (Fin n)) (hn : NoGoodColour Q)
    (hm : ∀ J : SimpleGraph (Fin n), J ≤ Q → J.edgeFinset.card < Q.edgeFinset.card →
      ∃ c, GoodEdgeColoring J c) {x y : Fin n} (xy : Q.Adj x y) :
    ∃ u v, u≠v ∧ Q.Adj x u ∧ Q.Adj y u ∧ Q.Adj x v ∧ Q.Adj y v := by
  classical
  let E : Finset (Sym2 (Fin n)) := {s(x,y)}
  let J := Q.deleteEdges E
  have lt : J.edgeFinset.card < Q.edgeFinset.card := by
    dsimp [J]
    rw [edgeFinset_deleteEdges]
    apply card_lt_card
    refine ⟨sdiff_subset,fun hh => ?_⟩
    have he : s(x,y)∈Q.edgeFinset := by simpa using xy
    exact (mem_sdiff.mp (hh he)).2 (mem_singleton_self _)
  obtain ⟨c,cs,ct⟩ := hm J (Q.deleteEdges_le E) (by
    convert! lt using 1 <;> congr 3 <;> apply Subsingleton.elim)
  have forced (b : Bool) : ∃ z, Q.Adj x z ∧ Q.Adj y z ∧ c x z=b := by
    by_contra fail
    let f (i j : Fin n) := if s(i,j)=s(x,y) then b else c i j
    have fs (i j : Fin n) : f i j=f j i := by
      unfold f
      rw [Sym2.eq_swap,cs i j]
    have bad (i j k : Fin n) (jk : Q.Adj j k) (ki : Q.Adj k i)
        (h : s(i,j)=s(x,y)) (a : f i j=f j k) (d : f j k=f k i) : False := by
      have hcol : f i j=b := if_pos h
      have neq (z : Fin n) (xz : Q.Adj x z) (yz : Q.Adj y z) : s(x,z)≠s(x,y) := by
        simp [yz.ne.symm, xy.ne]
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact fail ⟨k,ki.symm,jk,by
          have e := (fs i k).trans ((a.trans d).symm.trans hcol)
          simpa only [f,if_neg (neq k ki.symm jk)] using e⟩
      · exact fail ⟨k,jk,ki.symm,by
          have e := a.symm.trans hcol
          simpa only [f,if_neg (neq k jk ki.symm)] using e⟩
    apply hn
    refine ⟨f,fs,?_⟩
    rintro i j k ij jk ki ⟨a,d⟩
    by_cases h : s(i,j)=s(x,y)
    · exact bad i j k jk ki h a d
    by_cases t : s(j,k)=s(x,y)
    · exact bad j k i ki ij t d (a.trans d).symm
    by_cases w : s(k,i)=s(x,y)
    · exact bad k i j ij jk w (a.trans d).symm a
    exact ct i j k (deleteEdges_adj.mpr ⟨ij,by simpa [E] using h⟩)
      (deleteEdges_adj.mpr ⟨jk,by simpa [E] using t⟩)
      (deleteEdges_adj.mpr ⟨ki,by simpa [E] using w⟩)
      ⟨by simpa only [f,if_neg h,if_neg t] using a,by simpa only [f,if_neg t,if_neg w] using d⟩
  obtain ⟨u,xu,yu,hu⟩ := forced true
  obtain ⟨v,xv,yv,hv⟩ := forced false
  exact ⟨u,v,by intro e; subst v; simp [hu] at hv,xu,yu,xv,yv⟩

#print axioms two_triangles_of_minimal
end Erdos151.Order67.G14
