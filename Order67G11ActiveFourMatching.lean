import Order67G11CoreCover
import Order67Generalisation14DegreeEightProof

/-! The complement of a maximum independent four cannot contain a
matching of size two. A pair of retained vertices must have a common
neighbour in the saturated link. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna LinkBounds RootedColoring G12
open scoped Classical

variable {V : Type} [Fintype V] {L F : SimpleGraph V} {A B : Finset V}


theorem no_two_pairs (tri : F.CliqueFree 3) (diam : DiameterTwo F)
    (ind : F.IsIndepSet A) (mx : ∀ T : Finset V, F.IsIndepSet T → T.card ≤ A.card)
    (size : A.card = 4) (cover : ∀ v, v ∉ A → v ∈ B) (avoid : ∀ v ∈ B, v ∉ A)
    (card : B.card = 4) {x y z w : V}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hw : w ∈ B)
    (xy : F.Adj x y) (zw : F.Adj z w) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) : False := by
  have eq : B = {x,y,z,w} := by
    symm
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff,hx,hy,hz,hw]) ?_
    simp [card,xy.ne,xz,xw,yz,yw,zw.ne]
  have other {u v : V} (hv : v ∈ B) (uv : F.Adj u v) : ∃ a ∈ A, ¬F.Adj a u := by
    by_contra! bad
    have sep : F.IsIndepSet (↑(insert v A) : Set V) := by
      have all (a) (ha : a ∈ insert v A) : F.Adj a u := by
        rcases mem_insert.mp ha with rfl|h
        · exact uv.symm
        exact bad _ h
      intro a ha b hb _ ab
      exact tri _ (is3Clique_triple_iff.mpr ⟨ab,all a ha,all b hb⟩)
    have h := mx _ sep
    rw [card_insert_of_notMem (avoid _ hv)] at h
    omega
  have both {a b} (ha : a ∈ A) (hb : b ∈ A) :
      (F.Adj a x ∧ F.Adj b x) ∨ (F.Adj a y ∧ F.Adj b y) ∨
        (F.Adj a z ∧ F.Adj b z) ∨ (F.Adj a w ∧ F.Adj b w) := by
    have common : ∃ v, F.Adj a v ∧ F.Adj b v := by
      by_cases e : a=b
      · subst b
        obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (A.erase a).card by
          rw [card_erase_of_mem ha,size]; decide)
        obtain ⟨ne,mem⟩ := mem_erase.mp hd
        obtain ⟨v,av,_⟩ := diam a d ne.symm (ind ha mem ne.symm)
        exact ⟨v,av,av⟩
      exact diam a b e (ind ha hb e)
    obtain ⟨v,av,bv⟩ := common
    have m := cover v (fun h => ind ha h av.ne av)
    simp only [eq,mem_insert,mem_singleton] at m
    grind
  have side (a) : (¬F.Adj a x ∨ ¬F.Adj a y) ∧ (¬F.Adj a z ∨ ¬F.Adj a w) := by
    constructor
    · by_contra! e
      exact tri _ (is3Clique_triple_iff.mpr ⟨e.1,e.2,xy⟩)
    · by_contra! e
      exact tri _ (is3Clique_triple_iff.mpr ⟨e.1,e.2,zw⟩)
  obtain ⟨a,ha,ax⟩ := other hy xy
  obtain ⟨b,hb,by'⟩ := other hx xy.symm
  obtain ⟨c,hc,cz⟩ := other hw zw
  obtain ⟨d,hd,dw⟩ := other hz zw.symm
  have ab := both ha hb
  have ac := both ha hc
  have ad := both ha hd
  have bc := both hb hc
  have bd := both hb hd
  have sa := side a
  have sb := side b
  have sc := side c
  have sd := side d
  rcases ab with g|g|g|g
  · exact ax g.1
  · exact by' g.2
  · have aw := sa.2.resolve_left (not_not.mpr g.1)
    have bw := sb.2.resolve_left (not_not.mpr g.2)
    simp only [ax,by',cz,aw,bw,false_and,and_false,or_false,false_or] at ac bc
    exact sc.1.elim (fun e => e bc.2) (fun e => e ac.2)
  · have az := sa.2.resolve_right (not_not.mpr g.1)
    have bz := sb.2.resolve_right (not_not.mpr g.2)
    simp only [ax,by',dw,az,bz,false_and,and_false,or_false,false_or] at ad bd
    exact sd.1.elim (fun e => e bd.2) (fun e => e ad.2)

#print axioms no_two_pairs
end Erdos151.Order67.G11Core
