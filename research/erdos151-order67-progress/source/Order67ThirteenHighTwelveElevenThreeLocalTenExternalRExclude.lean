import Order67ThirteenHighTwelveElevenThreeLocalTenExternalRSuccessor
import Order67ThirteenHighTwelveElevenThreeLocalTenExternalRSix
import Order67ThirteenHighTwelveElevenThreeLocalTenExternalRSeven
import Order67ThirteenHighTwelveElevenThreeTenFiveAllHighs

/-! An external (10,5) high has a local eleven successor omitting the hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_ten_old_external_ten_five_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw5 : spokes G H w = 5) : False := by
  obtain ⟨I,hI,hLocal,hI11,huI,hRet,hTotal,hStep⟩ :=
    rank_twelve_eleven_three_unique_hub_ten_old_external_ten_five_local_eleven
      c hH hAlpha hSpokes huH hu11 hu3 hUnique hs hs10 hw hw10 hw5
  let C := bareRow G w
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  have hC5 : (C ∩ H).card = 5 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) w).1
    change (C ∩ H).card + spokes G H w = bareDegree G w at hc
    omega
  have hOld := card_sdiff_add_card_inter C I
  have hNew := card_sdiff_add_card_inter I C
  rw [inter_comm I C] at hNew
  have hLost : (C \ I).card ≤ 1 := hStep.lost
  have hSub : I ∩ H ⊆ (C ∩ H) ∪ (I \ C) := by
    intro x hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
    by_cases hxC : x ∈ C
    · exact mem_union_left _ (mem_inter.mpr ⟨hxC,hxH⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hxI,hxC⟩)
  have hWide := (card_le_card hSub).trans (card_union_le _ _)
  have hWidth : (I ∩ H).card ≤ 7 := by omega
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  by_cases h6 : (I ∩ H).card ≤ 6
  · exact rank_twelve_eleven_three_unique_hub_ten_old_eleven_six_highs_impossible
      c hH hAlpha hSpokes huH hu11 hu3 hUnique hs hs10 hI hLocal hI11 huI h6 hRet hTotal hwH
  have h7 : (I ∩ H).card = 7 := by omega
  have hKeep := rank_twelve_ten_to_eleven_five_to_seven_retains_highs hC10 hI11 hC5 h7 hLost
  have hBare := (rank_twelve_eleven_three_ten_old_high_forces_external_independent
    c hH hAlpha hSpokes huH hu11 hu3 hs hs10).2.2
  have hsw := hBare w hw
  have hsI := hKeep (mem_inter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,⟨hsw.1.symm,fun ⟨z,hwz,hsz⟩ => hsw.2 ⟨z,hsz,hwz⟩⟩⟩,(mem_inter.mp hs).2⟩)
  have hOnly : I ∩ H ⊆ bareRow G u := by
    intro x hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
    by_contra hxB
    have hxu : x ≠ u := fun h => huI (h ▸ hxI)
    exact hI hsI hxI (fun h => hxB (h ▸ (mem_inter.mp hs).1))
      (hBare x (mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxB⟩⟩)).1
  exact rank_twelve_eleven_three_unique_hub_ten_old_eleven_seven_old_highs_impossible
    c hH hAlpha hSpokes huH hu11 hu3 hUnique hs hs10 hI hLocal hI11 huI h7 hOnly
      (ne_of_mem_erase hw) hRet hTotal hwH

#print axioms rank_twelve_eleven_three_unique_hub_ten_old_external_ten_five_impossible
end Erdos151.Order67