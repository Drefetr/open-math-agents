import Order67PEmptyFourMaximumTypeA


/-! A selected type A needs three omitted inactive highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_maximum_selected_a_needs_three_omitted_inactive
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let K := X.filter fun x => ∀ y ∈ U, ¬ G.Adj x y
    (I ∩ X ⊆ K) ∧
      (∀ a ∈ I ∩ X, bareDegree G a = 10 → 3 ≤ (K \ I).card) := by
  intro U X K
  obtain ⟨hUI,hd,_,_⟩ := noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hI hI13
  change U ⊆ I at hUI
  have hT (a : Fin 67) (ha : a ∈ I ∩ X) : a ∈ K := by
    obtain ⟨haI,haX⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨haX,fun y hy h => hI haI (hUI hy) h.ne h⟩
  refine ⟨fun a ha => hT a ha,?_⟩
  intro a ha hb
  obtain ⟨haI,haH,haU⟩ := (mem_inter.mp ha).imp_right mem_sdiff.mp
  have haS : a ∈ I ∩ H := mem_inter.mpr ⟨haI,haH⟩
  have hDef := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) haS
  have hSp := hSpokes a haH
  have hn8 : spokes G H a ≠ 8 := fun h => haU (mem_filter.mpr ⟨haH,h⟩)
  have ha7 : spokes G H a = 7 := by omega
  have hAvoid := (noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP
    hCount haH ha7 hb).2
  have hSub : H.filter (Bare G a) ⊆ K \ I := by
    intro y hy
    obtain ⟨hyH,hay⟩ := mem_filter.mp hy
    have hyI : y ∉ I := fun h => hI haI h hay.1.ne hay.1
    have hyU : y ∉ U := fun h => hyI (hUI h)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyH,hyU⟩,hAvoid y hyH hay⟩,hyI⟩
  have hh := card_le_card hSub
  change bareContacts G H a ≤ _ at hh
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
  omega

#print axioms noP_four_maximum_selected_a_needs_three_omitted_inactive
end Erdos151.Order67.ThirteenHighThirteen