import Far26Coverage
import Order67FourFiveEighteenEdge49Closure
import Order67FourFiveEighteenEdge49Far27Verified
import Order67FourFiveEighteenEdge50Witness

/-! The minimum number of edges of an order-eighteen (4, 5) graph is fifty. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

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

open Classical in
/-- Exact density directly closes the order-eighteen residue at nine anchors. -/
theorem nine_anchor_eighteen_effective_ge_52_of_exact_density {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 18) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hEff
  have hUpper := nine_anchor_eighteen_effective_fifty_one_edges_le_49 hG hNo14 hI hLocal
    hSize hOrder (by omega)
  have hLower := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => four_five_eighteen_edges_ge_50)
  omega

#print axioms four_five_eighteen_exact_minimum
#print axioms nine_anchor_eighteen_effective_ge_52_of_exact_density

end Erdos151.Order67
