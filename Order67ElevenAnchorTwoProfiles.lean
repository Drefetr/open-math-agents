import Order67ElevenAnchorThreeProfiles
import Order67ElevenAnchorTwoOrThreeProfile

/-! The all-size-two active case cannot cover the five-vertex residue. -/
namespace Erdos151.Order67
open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_final_two_profiles
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) :
    let s := ∑ x ∈ univ \ I, min (bareContacts G I x) 2
    let R := residue (G := G) I
    let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    s = 73 ∧ R.card = 5 ∧ e = 5 ∧
      [s,R.card,e,c 0,c 1,c 2,c 3] ∈
        [[73,5,5,0,1,2,8], [73,5,5,0,2,0,9]] := by
  obtain ⟨hs,hR,he,rows⟩ := eleven_anchor_final_three_profiles hG hNo14 hI hLocal hSize hCut
  exact ⟨hs,hR,he,eleven_three_rows_to_two rows
    (eleven_anchor_residue_le_size_two_of_profile hG hNo14 hI hLocal hSize)⟩

end Erdos151.Order67
