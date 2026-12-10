import Order67ThirteenHighTwelveElevenThreeLocalNoAOldTypes

/-! A grade-ten old spoke constrains every external high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_local_no_a_ten_spoke_external_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10)
    (hw : w ∈ (H \ bareRow G u).erase u) :
    bareDegree G w ≤ 9 ∧ (bareDegree G w = 9 → spokes G H w = 7) ∧
    ∃ t ∈ bareRow G u ∩ H, t ≠ s ∧ Bare G w t ∧ spokes G H t ≤ 6 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hTen := rank_twelve_eleven_three_local_row_no_nine_seven_ten_spoke_forces_external_independent c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hs hs10
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  have hwu := ne_of_mem_erase hw
  have hsW : Bare G s w := hTen.2.2 w hw
  have hws : Bare G w s := ⟨hsW.1.symm, fun ⟨a, hwa, hsa⟩ => hsW.2 ⟨a, hsa, hwa⟩⟩
  have hOld2 : bareContacts G S w = 2 := hCross.2 w hw
  have he : H.filter (Bare G w) = S.filter (Bare G w) := by
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hyH, hwy⟩
      have hyu : y ≠ u := by
        intro hyu
        subst y
        exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwy.1.symm, fun ⟨a, hua, hwa⟩ => hwy.2 ⟨a, hwa, hua⟩⟩⟩)
      have hyB : y ∈ B := by
        by_contra hn
        have hyW : y ∈ W := mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hn⟩⟩
        exact hTen.2.1 hw hyW hwy.1.ne hwy.1
      exact ⟨mem_inter.mpr ⟨hyB, hyH⟩, hwy⟩
    · rintro ⟨hyS, hwy⟩
      exact ⟨(mem_inter.mp hyS).2, hwy⟩
  have hHigh2 : bareContacts G H w = 2 := by
    change (H.filter (Bare G w)).card = 2
    rw [he]
    exact hOld2
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  have hCut2 := (bare_row_cut (G := G) (H := H) w).2
  change (bareRow G w ∩ H).card + spokes G H w = bareDegree G w at hCut
  change (bareRow G w ∩ H).card = bareContacts G H w at hCut2
  have hwCap := hSpokes w hwH
  have hsFilter : s ∈ S.filter (Bare G w) := mem_filter.mpr ⟨hs, hws⟩
  have hRem : ((S.filter (Bare G w)).erase s).card = 1 := by
    rw [card_erase_of_mem hsFilter]
    change bareContacts G S w - 1 = 1
    omega
  obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < ((S.filter (Bare G w)).erase s).card)
  have hts := ne_of_mem_erase ht
  have htFilter := mem_of_mem_erase ht
  have htS := (mem_filter.mp htFilter).1
  have hwt := (mem_filter.mp htFilter).2
  have htw : Bare G t w := ⟨hwt.1.symm, fun ⟨a, hta, hwa⟩ => hwt.2 ⟨a, hwa, hta⟩⟩
  have hPos : 1 ≤ bareContacts G W t := by
    apply Nat.succ_le_of_lt
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, htw⟩⟩
  have htCross := hCross.1 t htS
  have htCap := hSpokes t (mem_inter.mp htS).2
  change bareContacts G W t = 2 * (7 - spokes G H t) at htCross
  have ht6 : spokes G H t ≤ 6 := by omega
  exact ⟨by omega, by omega, ⟨t, htS, hts, hwt, ht6⟩⟩

#print axioms rank_twelve_eleven_three_local_no_a_ten_spoke_external_grade_cap
end Erdos151.Order67
