import Order67PEmptyGradeCaps
import Order67PEmptyQualifyingTerminal
import Order67PEmptyLowPuritySuccessors

/-! The terminal overlap excludes the ten-hub matching and leaves profile. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_ten_eight_spoke_eight_selected_profile_false
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    (hEight : (I ∩ H.filter (fun y => spokes G H y = 8)).card = 8)
    (hMate : ∀ u ∈ I ∩ H.filter (fun y => spokes G H y = 8), 0 < bareContacts G H u)
    (hRaw : (∑ x ∈ I, bareDegree G x) ≤ 97) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let M := I ∩ U
  let L := lows H
  let d := bareContacts G I
  have hU10 : U.card = 10 := hTotal
  have hM8 : M.card = 8 := hEight
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP (by rw [hTotal]; decide)
  have hPure (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8)
      (y : Fin 67) (hy : y ∉ H) (hxy : G.Adj x y) : Bare G x y :=
    noP_ten_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP hx hx8 (by omega) hy hxy
  have hCap (y : Fin 67) (_ : y ∈ L) : (M.filter (fun u => Bare G u y)).card ≤ d y := by
    apply card_le_card
    intro u hu
    obtain ⟨huM,huy⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_inter.mp huM).1, huy.1.symm,
      fun ⟨z,hzy,hzu⟩ => huy.2 ⟨z,hzu,hzy⟩⟩
  have hWitness (u : Fin 67) (hu : u ∈ M) : ∃ y ∈ L, Bare G u y ∧ 3 ≤ d y := by
    obtain ⟨huI,huU⟩ := mem_inter.mp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    obtain ⟨v,hv⟩ := card_pos.mp (hMate u hu)
    obtain ⟨hvH,huv⟩ := mem_filter.mp hv
    obtain ⟨J,hJ,_,hvJ,_,hK⟩ :=
      noP_eight_spoke_qualifying_terminal hG hNo14 hH hLow hSpokes hAlpha hP
        hGrade hNear (by rw [hTotal]; decide) huH hu8 hvH huv.1
    have huJ : u ∉ J := fun h => hJ h hvJ huv.1.ne huv.1
    let C := L.filter (Bare G u)
    have hEq : C ∩ J = (J \ H).filter (Bare G u) := by
      ext x
      simp only [C,L,lows,mem_filter,mem_inter,mem_sdiff,mem_univ,true_and]
      tauto
    have hOverlap := noP_overlap_of_low_purity hG hNo14 hH hLow hSpokes hAlpha hP
      hI hJ huH hu8 huI huJ hvH hvJ huv hPure
    change M.card + (J ∩ U).card + (C ∩ J).card ≤ U.card + 8 + ∑ y ∈ C, (d y - 2) at hOverlap
    change 11 ≤ (J ∩ U).card + bareContacts G (J \ H) u at hK
    rw [hEq] at hOverlap
    change M.card + (J ∩ U).card + bareContacts G (J \ H) u ≤
      U.card + 8 + ∑ y ∈ C, (d y - 2) at hOverlap
    by_contra! hNone
    have hz : ∑ y ∈ C, (d y - 2) = 0 := by
      apply sum_eq_zero
      intro y hy
      obtain ⟨hyL,huy⟩ := mem_filter.mp hy
      have := hNone y hyL huy
      omega
    omega
  have hMass := card_le_three_mul_excess_of_spoke_witness M L (fun u y => Bare G u y) d hCap hWitness
  have hFloor := maximum_raw_sum_ge_ninety_five_add_low_excess (H := H) hNo14 hI hI13
  change 95 + (∑ y ∈ L, (d y - 2)) ≤ _ at hFloor
  omega

#print axioms noP_ten_eight_spoke_eight_selected_profile_false

end Erdos151.Order67.ThirteenHighThirteen
