import Order67ElevenAnchorCataloguePhysical
import Order67ElevenAnchorOneActive
import Order67ElevenAnchorTwoActive
import Order67ElevenAnchorTwoOnes
import Order67ElevenAnchorOneTwoTwo
import Order67ElevenAnchorTwoOrThreeProfile
import Order67ElevenAnchorSixSix
import Order67ElevenAnchorSixSeven
import Order67ElevenAnchorSixEight
import Order67ElevenAnchorSixNine
import Order67ElevenAnchorSixTen

/-! Every physical profile in the 52-row score-at-most-73 catalogue is impossible.
Orders four and five are resolved by bounds on the ordinary anchor links. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private def coveredRow (r : List Nat) : Bool :=
  match r with
  | [_,z,e,c0,c1,c2,c3] => decide (
      (c0 = 0 ∧ c1 = 0 ∧ c2 < z) ∨
      (c3 = 10 ∧ 2 < z) ∨
      (c3 = 9 ∧ 0 < c2 ∧ 4 < z) ∨
      (z = 5 ∧ c1 = 2 ∧ c3 = 9) ∨
      (z = 5 ∧ c1 = 1 ∧ c2 = 2 ∧ c3 = 8) ∨
      (z = 6 ∧ (e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10)))
  | _ => false

private theorem allCovered : elevenAnchorProfiles73.all coveredRow = true := by decide +kernel

open Classical in
theorem effective_floor_at_local_eleven_ge_seventy_four_from_links
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    74 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  classical
  let s := ∑ x ∈ univ \ I, min (bareContacts G I x) 2
  let R := residue (G := G) I
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  change 74 ≤ s
  by_contra! small
  have cut : s ≤ 73 := by omega
  have profile : [s,R.card,e,c 0,c 1,c 2,c 3] ∈ elevenAnchorProfiles73 :=
    eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize cut
  have covered := List.all_eq_true.mp allCovered _ profile
  rw [coveredRow,decide_eq_true_eq] at covered
  have counts (j : Fin 4) : (I.filter fun t => (privateGroup (G := G) I t).card = j.val).card = c j := by
    congr 1
    ext t
    rw [mem_filter,mem_filter]
    refine and_congr_right fun ht => ?_
    rw [← eleven_anchor_private_size_eq hNo14 hI hSize ht]
    exact Fin.val_inj
  rcases covered with ⟨h0,h1,hz⟩ | ⟨h10,hz⟩ | ⟨h9,h2,hz⟩ | ⟨hz,h1,h3⟩ |
    ⟨hz,h1,h2,h3⟩ | ⟨hz,he⟩
  · exact (Nat.not_le_of_lt hz)
      (eleven_anchor_residue_le_size_two_of_profile hG hNo14 hI hLocal hSize h0 h1)
  · exact (Nat.not_le_of_lt hz)
      (eleven_anchor_ten_saturated_residue_le_two hG hNo14 hI hLocal hSize ((counts 3).trans h10))
  · have hPos : 0 < (I.filter fun t => (privateGroup (G := G) I t).card = 2).card := (counts 2).symm ▸ h2
    obtain ⟨b,hb⟩ := card_pos.mp hPos
    exact (Nat.not_le_of_lt hz)
      (eleven_anchor_nine_saturated_residue_le_four hG hNo14 hI hLocal hSize
        ((counts 3).trans h9) ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩)
  · exact eleven_anchor_five_two_ones_profile_excluded hG hNo14 hI hLocal hSize hz
      ((counts 1).trans h1) ((counts 3).trans h3)
  · exact eleven_anchor_five_one_two_two_profile_excluded hG hNo14 hI hLocal hSize hz
      ((counts 1).trans h1) ((counts 2).trans h2) ((counts 3).trans h3)
  · rcases he with he | he | he | he | he
    · exact eleven_anchor_six_six_excluded hG hNo14 hI hLocal hSize cut hz he
    · exact eleven_anchor_six_seven_excluded hG hNo14 hI hLocal hSize cut hz he
    · exact eleven_anchor_six_eight_excluded hG hNo14 hI hLocal hSize cut hz he
    · exact eleven_anchor_six_nine_excluded hG hNo14 hI hLocal hSize cut hz he
    · exact eleven_anchor_six_ten_excluded hG hNo14 hI hLocal hSize cut hz he

end Erdos151.Order67
