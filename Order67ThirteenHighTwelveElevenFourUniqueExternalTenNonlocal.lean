import Order67ThirteenHighTwelveElevenFourUniqueOtherExternalGrade

/-! The forced external (10,5) high has a nonlocal bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_external_ten_five_nonlocal
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hInd : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hqT : q ∈ T) (hq10 : bareDegree G q = 10) :
    ¬ OrdinaryLocal G (bareRow G q) := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let P := S.filter (fun x => bareDegree G x = 10)
  have hqW := hSub hqT
  have hqB := (mem_sdiff.mp (mem_of_mem_erase hqW)).2
  have hqProf := rank_twelve_eleven_four_unique_hub_triple_ten_three_old c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hSat := rank_twelve_eleven_four_unique_hub_three_old_saturates_row c hH hAlpha hSpokes
    huH hu11 hu4 hUnique hqW hqProf.1
  have hP1 : P.card = 1 := hSat.2.1
  obtain ⟨ s, hsS, hs10, hs5, hsNotQ, hsAll ⟩ :=
    rank_twelve_eleven_four_unique_hub_old_ten_geometry c hH hAlpha hSpokes
      huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10
  have hsP : s ∈ P := mem_filter.mpr ⟨ hsS, hs10 ⟩
  have hGrades : ∀ x ∈ bareRow G q ∩ H, bareDegree G x ≤ 9 := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hqx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxu : x ≠ u := by
      intro he
      subst x
      exact hqB (mem_filter.mpr ⟨ mem_univ _, ⟨ hqx.1.symm, fun ⟨ z, huz, hqz ⟩ => hqx.2 ⟨ z, hqz, huz ⟩ ⟩ ⟩)
    by_cases hxB : x ∈ B
    · have hxS : x ∈ S := mem_inter.mpr ⟨ hxB, hxH ⟩
      have hCap := rank_twelve_eleven_four_neighbor_grade_le_ten c hH hAlpha hSpokes
        huH hu11 hu4 hxH (mem_filter.mp hxB).2
      by_contra hn
      have hx10 : bareDegree G x = 10 := by omega
      have hxP : x ∈ P := mem_filter.mpr ⟨ hxS, hx10 ⟩
      have hxs : x = s := (card_le_one.mp (by omega : P.card ≤ 1)) x hxP s hsP
      subst x
      have hsq : Bare G s q := ⟨ hqx.1.symm, fun ⟨ z, hsz, hqz ⟩ => hqx.2 ⟨ z, hqz, hsz ⟩ ⟩
      exact hsNotQ hsq
    · have hxq : x ≠ q := Ne.symm hqx.1.ne
      have hxW : x ∈ W.erase q := mem_erase.mpr ⟨ hxq, mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, hxB ⟩ ⟩ ⟩
      exact rank_twelve_eleven_four_unique_hub_other_external_grade_le_nine c hH hAlpha hSpokes
        huH hu11 hu4 hUnique hT3 hInd hSub hqT hq10 hxW
  exact rank_twelve_ten_five_low_grade_spokes_bare_row_not_local c hq10 hqProf.2 hGrades

#print axioms rank_twelve_eleven_four_unique_hub_external_ten_five_nonlocal
end Erdos151.Order67
