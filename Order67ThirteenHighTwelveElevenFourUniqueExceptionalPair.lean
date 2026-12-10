import Order67ThirteenHighTwelveElevenFourUniqueExternalTenNonlocal

/-! The forced pair are the only non-hub highs above grade nine. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_exceptional_pair
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hqT : q ∈ T) (hq10 : bareDegree G q = 10) :
    ∃ s ∈ bareRow G u ∩ H, bareDegree G s = 10 ∧ spokes G H s = 5 ∧
      ¬ Bare G s q ∧ ((H \ bareRow G u).erase u).erase q ⊆ bareRow G s ∧
      ∀ x ∈ H, x ≠ u → x ≠ q → x ≠ s → bareDegree G x ≤ 9 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let P := S.filter (fun x => bareDegree G x = 10)
  have hqW := hSub hqT
  have hqProf := rank_twelve_eleven_four_unique_hub_triple_ten_three_old c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hSat := rank_twelve_eleven_four_unique_hub_three_old_saturates_row c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hqW hqProf.1
  have hP1 : P.card = 1 := hSat.2.1
  obtain ⟨ s, hsS, hs10, hs5, hsNotQ, hsAll ⟩ :=
    rank_twelve_eleven_four_unique_hub_old_ten_geometry c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hsP : s ∈ P := mem_filter.mpr ⟨ hsS, hs10 ⟩
  refine ⟨ s, hsS, hs10, hs5, hsNotQ, hsAll, ?_ ⟩
  intro x hxH hxu hxq hxs
  by_cases hxB : x ∈ B
  · have hxS : x ∈ S := mem_inter.mpr ⟨ hxB, hxH ⟩
    have hCap := rank_twelve_eleven_four_neighbor_grade_le_ten c hH hAlpha hSpokes
      huH hu11 hu4 hxH (mem_filter.mp hxB).2
    by_contra hn
    have hx10 : bareDegree G x = 10 := by omega
    have hxP : x ∈ P := mem_filter.mpr ⟨ hxS, hx10 ⟩
    exact hxs ((card_le_one.mp (by omega : P.card ≤ 1)) x hxP s hsP)
  · have hxW : x ∈ W.erase q := mem_erase.mpr ⟨ hxq, mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, hxB ⟩ ⟩ ⟩
    exact rank_twelve_eleven_four_unique_hub_other_external_grade_le_nine c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10 hxW

#print axioms rank_twelve_eleven_four_unique_hub_exceptional_pair
end Erdos151.Order67
