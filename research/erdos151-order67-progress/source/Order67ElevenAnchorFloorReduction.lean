import Order67ElevenAnchorFourResidue
import Order67ElevenAnchorFiveFourPhysical
import Order67ElevenAnchorFiveSix
import Order67ElevenAnchorFiveSeven
import Order67ElevenAnchorSixSix
import Order67ElevenAnchorSixSeven
import Order67ElevenAnchorSixTen

/-! Reduce the eleven-anchor floor to the remaining three residue cases. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
def ElevenAnchorResidueExclusion (order edges : Nat) : Prop :=
  ∀ {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)},
    G.CliqueFree 4 → (∀ K, Safe G K → K.card ≤ 13) → G.IsIndepSet I → OrdinaryLocal G I →
    I.card = 11 → (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73 →
    (residue (G := G) I).card = order →
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = edges → False

private theorem eleven_profile_order_range :
    elevenAnchorProfiles73.all (fun row =>
      decide (4 ≤ row[1]?.getD 0 ∧ row[1]?.getD 0 ≤ 6)) = true := by
  decide +kernel

open Classical in
theorem effective_floor_at_local_eleven_of_remaining_cases
    (fiveFive : ElevenAnchorResidueExclusion 5 5)
    (sixEight : ElevenAnchorResidueExclusion 6 8) (sixNine : ElevenAnchorResidueExclusion 6 9)
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    74 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hn
  have hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73 := by omega
  let R := residue (G := G) I
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  have hProfile := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut
  have hOrders := of_decide_eq_true (List.all_eq_true.mp eleven_profile_order_range _ hProfile)
  change 4 ≤ R.card ∧ R.card ≤ 6 at hOrders
  have hCases : R.card = 4 ∨ R.card = 5 ∨ R.card = 6 := by omega
  have hUpper := eleven_profile_edge_limits _ _ _ _ _ _ _ hProfile
  have hLower := eleven_anchor_residual_edge_floor hG hNo14 hI hSize
  change elevenAnchorResidualEdgeFloor R.card ≤ e at hLower
  rcases hCases with h4 | h5 | h6
  · exact eleven_anchor_four_residue_impossible hG hNo14 hI hLocal hSize hCut h4
  · have hl : 4 ≤ e := by simpa [h5, elevenAnchorResidualEdgeFloor] using hLower
    have hu : e ≤ 7 := hUpper.2.1 h5
    have he : e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
    rcases he with he | he | he | he
    · exact eleven_anchor_five_four_residue_impossible hG hNo14 hI hLocal hSize hCut h5 he
    · exact fiveFive hG hNo14 hI hLocal hSize hCut h5 he
    · exact eleven_anchor_five_six_residue_impossible hG hNo14 hI hLocal hSize hCut h5 he
    · exact eleven_anchor_five_seven_residue_impossible hG hNo14 hI hLocal hSize hCut h5 he
  · have hl : 6 ≤ e := by simpa [h6, elevenAnchorResidualEdgeFloor] using hLower
    have hu : e ≤ 10 := hUpper.2.2 h6
    have he : e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 := by omega
    rcases he with he | he | he | he | he
    · exact eleven_anchor_six_six_excluded hG hNo14 hI hLocal hSize hCut h6 he
    · exact eleven_anchor_six_seven_excluded hG hNo14 hI hLocal hSize hCut h6 he
    · exact sixEight hG hNo14 hI hLocal hSize hCut h6 he
    · exact sixNine hG hNo14 hI hLocal hSize hCut h6 he
    · exact eleven_anchor_six_ten_excluded hG hNo14 hI hLocal hSize hCut h6 he

end Erdos151.Order67
