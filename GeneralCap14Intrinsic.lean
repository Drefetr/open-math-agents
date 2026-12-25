import GeneralLower
import Order67G11CoreEight

/-!
The order and excess inputs are consequences of intrinsic criticality.
Transport the general minimal witness to the existing order-independent
critical-graph results, with its original ambient marking.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)} {P : Finset (Fin n)}

theorem degree_eq (G : SimpleGraph (Fin n)) (v : Fin n) :
    graphDegree G v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rfl

theorem critical_of_witness (h4 : G.CliqueFree 4) (w : Witness G Q) :
    Order67.G11Core.Critical G Q := by
  have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
  have no : Order67.G14.NoGoodColour Q := w.2.1
  have minQ (J : SimpleGraph (Fin n)) (sub : J ≤ Q)
      (less : J.edgeFinset.card < Q.edgeFinset.card) :
      ∃ c, Erdos151.RootedColoring.GoodEdgeColoring J c := by
    apply w.2.2 J sub
    intro rev
    exact (not_le.mpr less) (card_le_card (SimpleGraph.edgeFinset_mono rev))
  have pos (v) (hv : v ∈ Order67.G11Core.active Q) : 8 ≤ Q.degree v := by
    obtain ⟨y,e⟩ := (Q.degree_pos_iff_mem_support v).mp (mem_filter.mp hv).2
    exact (degree_eq Q v) ▸ witnessDegree h4 w e
  have sz := Order67.G14.fifteen_of_critical Q free no pos minQ
  obtain ⟨edges,large⟩ := Order67.G14.sixty_one_edges_of_ramsey_core Q free no sz pos
  refine ⟨?_,free,no,minQ,sz,edges,pos,large,fun _ _ e =>
    Order67.G14.two_triangles_of_minimal Q no minQ e⟩
  intro v y e
  exact ⟨(w.1 e).1, fun h => h.2 (w.1 e).2⟩

theorem intrinsic_floors (h4 : G.CliqueFree 4) (w : Witness G Q) :
    21 ≤ order Q ∧ 8 ≤ exc Q := by
  have c := critical_of_witness h4 w
  have size : order Q = (Order67.G11Core.active Q).card := by
    unfold order gcount graphSupport Order67.G11Core.active
    congr 1
    ext v
    simp [Q.degree_pos_iff_mem_support, Q.mem_support]
  have mass : twice Q = 2 * (Q.edgeFinset.card : Int) := by
    unfold twice
    simp_rw [degree_eq]
    exact_mod_cast Q.sum_degrees_eq_twice_card_edges
  have f := c.excess_eight
  have q := c.twenty_one
  unfold exc
  omega

end Erdos151.GeneralLower.PaidDeletion.DirectBand
