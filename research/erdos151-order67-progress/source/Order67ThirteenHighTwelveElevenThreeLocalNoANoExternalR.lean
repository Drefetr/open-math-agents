import Order67ThirteenHighTwelveElevenThreeLocalNoAExternalElevenSeven

/-! Exclusion of external (10,5) in the unique-hub no-A branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_ten_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw5 : spokes G H w = 5) : False := by
  obtain ⟨I, hI, hLocal, hI11, huI, hRet, hTotal, hStep⟩ :=
    rank_twelve_eleven_three_unique_hub_no_a_external_ten_five_local_eleven c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hwW hw10 hw5
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hwW)).1
  have hCH5 : (bareRow G w ∩ H).card = 5 := by
    have hh := (bare_row_cut (G := G) (H := H) w).1
    omega
  have hChain : EnlargementChain (bareRow G w) I 1 := .step hStep.size hStep.lost (.refl I)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  by_cases hSmall : (I ∩ H).card ≤ 6
  · exact rank_twelve_eleven_three_unique_hub_no_a_no_ten_eleven_six_highs c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hI hLocal hI11 huI hSmall hRet hTotal hwH
  · have hSeven : (I ∩ H).card = 7 := by omega
    exact rank_twelve_eleven_three_unique_hub_no_a_external_ten_five_eleven_seven_impossible c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hwW hw10 hw5 hI hLocal hI11 huI hSeven hRet hTotal

#print axioms rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_ten_five
end Erdos151.Order67
