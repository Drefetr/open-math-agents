import Order67ElevenAnchorSeventyTwo
import Order67ElevenAnchorCataloguePhysical
import Order67ElevenAnchorFourResidue
import Order67ElevenAnchorFiveFourPhysical
import Order67ElevenAnchorFiveSix
import Order67ElevenAnchorFiveSeven
import Order67ElevenAnchorSixSix
import Order67ElevenAnchorSixSeven
import Order67ElevenAnchorSixEight
import Order67ElevenAnchorSixTen

/-! Subtarget configurations for eleven anchors on the order-67 graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_remaining_shapes
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) :
    let R := residue (G := G) I
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    (72 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) ∧
      ((R.card = 5 ∧ e = 5) ∨ (R.card = 6 ∧ e = 9)) := by
  exact eleven_anchor_profile_after_exclusions
    (eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut)
    (eleven_anchor_four_residue_impossible hG hNo14 hI hLocal hSize hCut)
    (eleven_anchor_five_four_residue_impossible hG hNo14 hI hLocal hSize hCut)
    (eleven_anchor_five_six_residue_impossible hG hNo14 hI hLocal hSize hCut)
    (eleven_anchor_five_seven_residue_impossible hG hNo14 hI hLocal hSize hCut)
    (eleven_anchor_six_six_excluded hG hNo14 hI hLocal hSize hCut)
    (eleven_anchor_six_seven_excluded hG hNo14 hI hLocal hSize hCut)
    (eleven_anchor_six_eight_excluded hG hNo14 hI hLocal hSize hCut)
    (eleven_anchor_six_ten_excluded hG hNo14 hI hLocal hSize hCut)

end Erdos151.Order67
