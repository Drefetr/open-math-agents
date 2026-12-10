import Order67PEmptyFiveIsolatedComplete
import Order67PEmptyFiveMixedEZeroComplete
import Order67PEmptyFiveMixedEOneNoAFinish
import Order67PEmptyFiveMixedEOneParents
import Order67PEmptyFiveMixedEOneAProfile
import Order67PEmptyFiveMixedEOneWithAFinish

/-! Empty P is impossible with exactly five eight-spoke highs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_eight_spoke_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  obtain ⟨u,hu,p,hp,hu8,hp8,hup⟩ :=
    noP_five_forces_bare_mixed_edge hG hNo14 hH hLow hSpokes hAlpha hP hCount
  have hMixed : ∃ u ∈ U, ∃ p ∈ X, Bare G u p :=
    ⟨u,mem_filter.mpr ⟨hu,hu8⟩,p,mem_sdiff.mpr ⟨hp,fun h => hp8 (mem_filter.mp h).2⟩,hup⟩
  have he := noP_five_mixed_exceptional_count_le_one hG hNo14 hH hLow hSpokes hAlpha hP hCount hMixed
  by_cases h0 : (U.filter fun x => bareDegree G x = 8).card = 0
  · exact noP_five_mixed_zero_exceptional_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hMixed h0
  · change (U.filter fun x => bareDegree G x = 8).card ≤ 1 at he
    have h1 : (U.filter fun x => bareDegree G x = 8).card = 1 := by omega
    by_cases hA : ∃ a ∈ H, bareDegree G a = 10 ∧ spokes G H a = 7
    · obtain ⟨z,hz,f,hz8,hz0,hQX,hInj,hLeaf⟩ :=
        noP_five_eone_parents hG hNo14 hH hLow hSpokes hAlpha hP hCount hMixed h1
      exact noP_five_mixed_eone_with_A_impossible_of_rows hG hNo14 hH hLow hSpokes hAlpha hP
        hCount hMixed h1 hz hz8 hz0 hQX hInj hLeaf hA
        (noP_five_mixed_eone_A_rows hG hNo14 hH hLow hSpokes hAlpha hP hCount hz hz8 hz0 hQX hLeaf)
    · exact noP_five_mixed_one_exceptional_noA_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hMixed h1 (fun a ha he => hA ⟨a,ha,he⟩)

#print axioms noP_five_eight_spoke_impossible
end Erdos151.Order67.ThirteenHighThirteen
