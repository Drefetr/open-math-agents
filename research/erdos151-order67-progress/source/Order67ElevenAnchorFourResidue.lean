import Order67ElevenAnchorFourTwoPhysical
import Order67ElevenAnchorFourThreePhysical

/-! No four-vertex residue remains below the eleven-anchor target. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_four_residue_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 4) : False := by
  let R := residue (G := G) I
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  have hLower : 2 ≤ e := by
    have h := eleven_anchor_residual_edge_floor hG hNo14 hI hSize
    simpa [R, e, hz, elevenAnchorResidualEdgeFloor] using h
  have hcat := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hcut
  have hUpper : e ≤ 3 := (eleven_profile_edge_limits _ _ _ _ _ _ _ hcat).1 hz
  have hCases : e = 2 ∨ e = 3 := by omega
  rcases hCases with h2 | h3
  · exact eleven_anchor_four_two_residue_impossible hG hNo14 hI hLocal hSize hcut hz h2
  · exact eleven_anchor_four_three_residue_impossible hG hNo14 hI hLocal hSize hcut hz h3

end Erdos151.Order67
