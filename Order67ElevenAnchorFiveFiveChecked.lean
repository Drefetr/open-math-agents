import Order67ElevenAnchorFiveFiveNineLarge
import Order67ElevenAnchorFiveFiveNineSmall
import Order67ElevenAnchorFiveFiveElevenLarge
import Order67ElevenAnchorFiveFiveElevenSmall

/-! Check both five-edge atlas labels and apply the physical exclusion. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

set_option maxHeartbeats 0 in
private theorem five_five_atlas_cases : ∀ i : Fin 14,
    i.val ∈ elevenResidueAtlasGood5 →
    ((atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card = 5 →
    i = 9 ∨ i = 11 := by
  decide +kernel

theorem eleven_five_five_checks : ElevenFiveFiveChecks := by
  intro i hi he sizes hSizes
  have hLabel := five_five_atlas_cases i hi he
  rcases eleven_five_five_profile_split sizes hSizes with rfl | hSmall
  · rcases hLabel with rfl | rfl
    · exact eleven_five_five_check_9_large
    · exact eleven_five_five_check_11_large
  · apply Bool.eq_false_iff.mpr
    intro hYes
    have hNo : Bool.not (elevenFiveFiveSearch
        (elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[i.val]?.getD #[])) sizes) = true := by
      rcases hLabel with rfl | rfl
      · exact List.all_eq_true.mp eleven_five_five_check_9_small sizes hSmall
      · exact List.all_eq_true.mp eleven_five_five_check_11_small sizes hSmall
    have hAbsurd : false = true := (congrArg Bool.not hYes.symm).trans hNo
    cases hAbsurd

open Classical in
theorem eleven_anchor_five_five_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 5)
    (he : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 5) : False :=
  eleven_anchor_five_five_excluded_of_checks eleven_five_five_checks hG hNo14 hI hLocal hSize hCut hz he

#print axioms eleven_anchor_five_five_excluded

end Erdos151.Order67
