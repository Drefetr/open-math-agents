import Order67ThirteenHighTenSelectedMatePair

namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem thirteen_ten_selected_mate_bare_eight_spokes_le_five_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) {H : Finset (Fin 67)}
    (hLow : ∀ x, x ∉ H → bareDegree G x ≤ 5) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hHighGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {u w : Fin 67} (hu : u ∈ H) (hw : w ∈ H)
    (hUdegree : 11 ≤ G.degree u) (hUbare : bareDegree G u = 8)
    (hUW : Bare G u w) : spokes G H u ≤ 5 := by
  obtain ⟨T, hTSub, hTCard, hTInd, hKInd, hK10, huK, hwK,
    hContacts, hLowContacts, hWidth, hGradeSum, hHighSum, hMarked⟩ :=
    thirteen_ten_selected_mate_bare_eight_width_floor hG hNo14 hAlpha
      hLow hH hSpokes hHighGrade hu hw hUdegree hUbare hUW
  obtain ⟨_, _, _, _, _, hWidthEq⟩ :=
    thirteen_ten_selected_mate_bare_eight_successor_counts hG hAlpha hH hu
      hUbare (hSpokes u hu) hTSub hTCard hTInd
  have hTle : (T ∩ H).card ≤ 2 := by
    calc
      (T ∩ H).card ≤ T.card := card_le_card inter_subset_left
      _ = 2 := hTCard
  omega

#print axioms thirteen_ten_selected_mate_bare_eight_spokes_le_five_round4
end Erdos151.Order67.ElevenHighThirteen
