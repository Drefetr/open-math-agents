import Order67FourFiveTwentyFourVerifiedDensity
import Order67FourFiveTwentyFourEdge103Exclusion
import Order67FourFiveEffective51E104Closure
import Order67NineAnchorTwentyFourFiftyTwoReduction

/-! Finish the order-24 endpoint of the effective-51 reduction. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem four_five_twenty_four_edges_ge_104 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 104 ≤ G.edgeFinset.card := by
  have hBase := residual_twenty_four_edges_ge_103 hG hGc
  by_contra! hSmall
  have hEq : G.edgeFinset.card = 103 := by omega
  exact four_five_twentyfour_edges_ne_103 hG hGc hEq

open Classical in
theorem nine_anchor_twenty_four_effective_ge_52 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 24) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51 := by omega
  let R := residue (G := G) I
  let E := (G.induce (R : Set (Fin 67))).edgeFinset.card
  have hRange := nine_anchor_twenty_four_effective_fifty_one_edge_range
    hG hNo14 hI hLocal hSize hOrder hEff
  change (103 ≤ E ∧ E ≤ 104) ∧ (E = 104 →
    ∃ a ∈ I, (privateGroup (G := G) I a).card = 2 ∧
      crossContacts (G := G) I R a = 7) at hRange
  by_cases h103 : E = 103
  · obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
    have hBE : B.edgeFinset.card = E := by simpa [R, E] using iso.card_edgeFinset_eq
    have hB103 : B.edgeFinset.card = 103 := hBE.trans h103
    exact four_five_twentyfour_edges_ne_103 hB hBc hB103
  · have h104 : E = 104 := by omega
    exact nine_anchor_effective51_order24_e104_impossible
      hG hNo14 hI hLocal hSize hOrder hEff h104

end Erdos151.Order67
