import Order67ElevenAnchorRemainingProfiles
import Order67ElevenAnchorCataloguePhysical
import Order67ElevenAnchorSixEight
import Order67ElevenAnchorTwoActive
import Order67ElevenAnchorTwoOrThreeProfile

/-! A direct score-73 floor uses only the sub-73 rows and two small link counts at order five. -/
namespace Erdos151.Order67
open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem effective_floor_at_local_eleven_ge_seventy_three_from_low_rows
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    73 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  classical
  let S := ∑ x ∈ univ \ I, min (bareContacts G I x) 2
  let R := residue (G := G) I
  let E := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  change 73 ≤ S
  by_contra! small
  have cut : S ≤ 73 := by omega
  have hProfile : [S,R.card,E,c 0,c 1,c 2,c 3] ∈ elevenAnchorProfiles73 :=
    eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize cut
  have hCount (j : Fin 4) : (I.filter fun t => (privateGroup (G := G) I t).card = j.val).card = c j := by
    congr 1
    ext t
    rw [mem_filter, mem_filter]
    refine and_congr_right fun ht => ?_
    rw [← eleven_anchor_private_size_eq hNo14 hI hSize ht]
    exact Fin.val_inj
  rcases eleven_anchor_below_73_shapes hProfile small with ⟨hR, h7 | h8⟩ | ⟨hR, h3 | h9⟩
  · exact eleven_anchor_six_seven_excluded hG hNo14 hI hLocal hSize cut hR h7
  · exact eleven_anchor_six_eight_excluded hG hNo14 hI hLocal hSize cut hR h8
  · obtain ⟨h0,h1,h2⟩ := h3
    have bound := eleven_anchor_residue_le_size_two_of_profile hG hNo14 hI hLocal hSize h0 h1
    change R.card ≤ c 2 at bound
    omega
  · obtain ⟨h9,h2⟩ := h9
    have p2 : 0 < (I.filter fun t => (privateGroup (G := G) I t).card = 2).card := by
      change 0 < (I.filter fun t => (privateGroup (G := G) I t).card = (2 : Fin 4).val).card
      rw [hCount 2,h2]
      decide
    obtain ⟨b,hb⟩ := card_pos.mp p2
    have bound := eleven_anchor_nine_saturated_residue_le_four hG hNo14 hI hLocal hSize
      ((hCount 3).trans h9) ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
    change R.card ≤ 4 at bound
    omega

end Erdos151.Order67
