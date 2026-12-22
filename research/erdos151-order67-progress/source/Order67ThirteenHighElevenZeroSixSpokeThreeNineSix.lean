import Order67ThirteenHighElevenZeroSixSpokeNineSixRequired
import Order67ThirteenHighElevenZeroSixSpokeNineSixTwoMore

/-! The grade-nine six-spoke branch requires at least three nine-six highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_grade_nine_six_spokes_has_three_nine_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) :
    3 ≤ (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card := by
  obtain ⟨u,hu,hu9,hu6⟩ := rank_eleven_grade_nine_six_spokes_requires_nine_six c hH hAlpha hSp hGrade
  obtain ⟨J,hJ,_,hStep,_,_,hLow,_,_⟩ := rank_eleven_six_spoke_nine_six_ten_successor
    c hH hAlpha hSp hGrade hu hu9 hu6
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  have huP : u ∈ P := mem_filter.mpr ⟨hu,hu9,hu6⟩
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hSub : (J ∩ H).filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6) ⊆ P.erase u := by
    intro x hx
    obtain ⟨hxJH,hxType⟩ := mem_filter.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxJH
    exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),mem_filter.mpr ⟨hxH,hxType⟩⟩
  have h := (rank_eleven_six_spoke_nine_six_step_two_more c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep).trans
    (card_le_card hSub)
  rw [card_erase_of_mem huP] at h
  change 3 ≤ P.card
  omega

#print axioms rank_eleven_grade_nine_six_spokes_has_three_nine_six
end Erdos151.Order67
