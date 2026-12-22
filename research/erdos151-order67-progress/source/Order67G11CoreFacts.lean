import Order67Generalisation14FifteenCore
import Order67Generalisation14CoreTriangles
import Order67Generalisation12SharedRoot

/-! The physical Ramsey core and the marked-degree facts for the elementary
weighted recurrence, at arbitrary order and safe cap at most thirteen. -/

namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring G14
open Generalisation12.Luna (labelOriginal markedGraph marked_original_card
  markedDegree_eq_markedGraph_degree original_partition)
open scoped Classical

variable {n s : Nat}

/-- All structural properties refer to the same edge-minimal core. -/
structure Critical (G Q : SimpleGraph (Fin n)) : Prop where
  sub : Q ≤ markedGraph (labelOriginal G)
  four : Q.CliqueFree 4
  no : NoGoodColour Q
  minimal : ∀ J : SimpleGraph (Fin n), J ≤ Q → J.edgeFinset.card < Q.edgeFinset.card →
    ∃ c, GoodEdgeColoring J c
  order : 15 ≤ (active Q).card
  edges : 61 ≤ Q.edgeFinset.card
  positive : ∀ x ∈ active Q, 8 ≤ Q.degree x
  large : ∃ x ∈ active Q, 9 ≤ Q.degree x
  triangles : ∀ x y, Q.Adj x y → ∃ a b, a ≠ b ∧ Q.Adj x a ∧ Q.Adj y a ∧
    Q.Adj x b ∧ Q.Adj y b

theorem exists_critical (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (no : NoGoodColour (markedGraph (labelOriginal G))) :
    ∃ Q, Critical G Q := by
  have sub : markedGraph (labelOriginal G) ≤ G := fun _ _ h => h.1
  obtain ⟨Q,hQ,q4,qno,qmin,hd⟩ := exists_minimal_uncolourable_core (h4.anti sub) no
  have pos (x) (hx : x ∈ active Q) := hd x (mem_filter.mp hx).2
  have order := fifteen_of_critical Q q4 qno pos qmin
  obtain ⟨edges,large⟩ := sixty_one_edges_of_ramsey_core Q q4 qno order pos
  exact ⟨Q,hQ,q4,qno,qmin,order,edges,pos,large,
    fun _ _ e => two_triangles_of_minimal Q qno qmin e⟩

theorem sum_degree_active (Q : SimpleGraph (Fin n)) :
    ∑ v ∈ active Q, Q.degree v = 2 * Q.edgeFinset.card := by
  rw [← Q.sum_degrees_eq_twice_card_edges]
  apply sum_subset (subset_univ _)
  intro x hx hx'
  by_contra h
  exact hx' (mem_filter.mpr ⟨hx,Nat.pos_of_ne_zero h⟩)

theorem Critical.degree_le {G Q : SimpleGraph (Fin n)} (core : Critical G Q)
    (v : Fin n) : Q.degree v ≤ G.degree v - bareDegree G v := by
  have h := Q.degree_le_of_le (v := v) core.sub
  have part := original_partition G v
  have eq := (markedDegree_eq_markedGraph_degree (labelOriginal G) v).symm.trans
    (marked_original_card G v)
  omega

/-- A uniform G11 input. The support, the marked sum and the high marked
degree all come from one physical core of the marked graph. -/
theorem noncolourable_facts (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Safe G T → T.card ≤ s) (hs : s ≤ 13)
    (no : NoGoodColour (markedGraph (labelOriginal G))) :
    61 ≤ (markedGraph (labelOriginal G)).edgeFinset.card ∧
      ∃ A : Finset (Fin n), 15 ≤ A.card ∧
        (∀ v ∈ A, 8 ≤ G.degree v - bareDegree G v ∧ bareDegree G v ≤ 5) ∧
        (∃ v ∈ A, 9 ≤ G.degree v - bareDegree G v) ∧
        122 ≤ ∑ v ∈ A, (G.degree v - bareDegree G v) := by
  obtain ⟨Q,core⟩ := exists_critical G h4 no
  refine ⟨core.edges.trans (card_le_card (edgeFinset_mono core.sub)),active Q,
    core.order,?_,?_,?_⟩
  · intro v hv
    have marked := (core.positive v hv).trans (core.degree_le v)
    have hdeg : G.degree v ≤ s := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    exact ⟨marked,by omega⟩
  · obtain ⟨v,hv,d⟩ := core.large
    exact ⟨v,hv,d.trans (core.degree_le v)⟩
  · have h := sum_le_sum (s := active Q) (fun v _ => core.degree_le v)
    rw [sum_degree_active] at h
    have := core.edges
    omega

/-- The two support facts needed in the numerical recurrence. -/
theorem noncolourable_population (G : SimpleGraph (Fin n)) (h4 : G.CliqueFree 4)
    (no : NoGoodColour (markedGraph (labelOriginal G))) :
    15 ≤ (univ.filter fun v => 8 ≤ G.degree v - bareDegree G v).card ∧
      ∃ x, 9 ≤ G.degree x - bareDegree G x := by
  obtain ⟨Q,core⟩ := exists_critical G h4 no
  obtain ⟨x,_,hx⟩ := core.large
  refine ⟨core.order.trans (card_le_card ?_),x,hx.trans (core.degree_le x)⟩
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, (core.positive v hv).trans (core.degree_le v)⟩

#print axioms noncolourable_population
#print axioms exists_critical
#print axioms sum_degree_active
#print axioms Critical.degree_le
#print axioms noncolourable_facts

end Erdos151.Order67.G11Core
