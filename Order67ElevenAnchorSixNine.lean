import Order67ElevenAnchorSixNineNoBare
import Order67ElevenAnchorSixNinePrism
import Order67ElevenAnchorSixNineSingle

/-! Exclude every nine-edge residue on six vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_six_nine_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9) : False := by
  obtain ⟨i, hi, e, hAdj⟩ := eleven_nine_residue_labels hG hNo14 hI hSize hR hE
  rcases hi with rfl | rfl | rfl | rfl
  · exact eleven_nine_single_triangle_excluded hG hNo14 hI hLocal hSize hCut hR hE 0 e hAdj
  · exact eleven_nine_prism_excluded_of_labels hG hNo14 hI hLocal hSize hCut hR hE e hAdj
  · exact eleven_nine_no_bare_excluded_of_labels hG hNo14 hI hLocal hSize hCut hR hE e hAdj
  · exact eleven_nine_single_triangle_excluded hG hNo14 hI hLocal hSize hCut hR hE 1 e hAdj

#print axioms eleven_anchor_six_nine_excluded

end Erdos151.Order67
