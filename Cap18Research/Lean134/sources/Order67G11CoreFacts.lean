import Order67Generalisation14FifteenCore
import Order67Generalisation14CoreTriangles
import Order67Generalisation12OriginalLabels

/-! The physical Ramsey core and the marked-degree facts for the elementary
weighted recurrence, at arbitrary order and safe cap at most thirteen. -/

namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring G14
open Generalisation12.Luna (labelOriginal markedGraph)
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

end Erdos151.Order67.G11Core
