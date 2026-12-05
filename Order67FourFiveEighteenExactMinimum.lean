import Far26Coverage
import Order67FourFiveEighteenEdge49Closure
import Order67FourFiveEighteenEdge49Far27Verified
import Order67FourFiveEighteenEdge50Witness

/-! The minimum number of edges of an order-eighteen (4, 5) graph is fifty. -/
namespace Erdos151.Order67

open Finset SimpleGraph

theorem four_five_eighteen_edges_ge_50 {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 50 ≤ G.edgeFinset.card :=
  four_five_eighteen_edges_ge_50_of_root_exclusions
    (fun _ _ => eighteen_edge49_far26_excluded_of_checked_cases eighteen_edge49_far26_cases_covered)
    (fun _ _ => eighteen_edge49_far27_excluded) hG hGc

theorem four_five_eighteen_exact_minimum :
    (∀ (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj],
      G.CliqueFree 4 → Gᶜ.CliqueFree 5 → 50 ≤ G.edgeFinset.card) ∧
    (∃ (G : SimpleGraph (Fin 18)) (_ : DecidableRel G.Adj),
      G.CliqueFree 4 ∧ Gᶜ.CliqueFree 5 ∧ G.edgeFinset.card = 50) :=
  ⟨fun _ _ => four_five_eighteen_edges_ge_50, four_five_eighteen_edge50_witness⟩

#print axioms four_five_eighteen_exact_minimum

end Erdos151.Order67
