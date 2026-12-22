import Order67ThirteenHighTwelveElevenThreeLocalNoAIndependentW

/-! A near-leaf tight ten selects two old and two external highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_two_old_two_external
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 5 ≤ bareContacts G (I \ H) q) :
    ((I ∩ H) ∩ (bareRow G u ∩ H)).card = 2 ∧
      (I ∩ ((H \ bareRow G u).erase u)).card = 2 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := I ∩ H
  let R := T ∩ S
  let V := I ∩ W
  have hTight := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_tight c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7 hI hI10 hWidth hRet
  have huI := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_omits_hub c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7 hI hI10 hWidth hRet
  have hqu : q ≠ u := Ne.symm (mem_filter.mp (mem_inter.mp hqS).1).2.1.ne
  have huCap : bareContacts G I u ≤ 2 := hTight.2.2 u huI hqu.symm
  have hR2 : R.card ≤ 2 := by
    have hs : R ⊆ I.filter (Bare G u) := by
      intro x hx
      have hxT := (mem_inter.mp hx).1
      have hxS := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨(mem_inter.mp hxT).1, (mem_filter.mp (mem_inter.mp hxS).1).2⟩
    have hh := card_le_card hs
    change R.card ≤ bareContacts G I u at hh
    omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hh
    omega
  have hOutside : (H \ B).card = 5 := by
    have hh := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hh
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hOutEq : T \ S = V := by
    ext x
    simp only [T, S, V, W, mem_sdiff, mem_inter, mem_erase]
    constructor
    · rintro ⟨⟨hxI, hxH⟩, hn⟩
      have hxu : x ≠ u := fun he => huI (he ▸ hxI)
      exact ⟨hxI, hxu, hxH, fun hxB => hn ⟨hxB, hxH⟩⟩
    · rintro ⟨hxI, _, hxH, hxB⟩
      exact ⟨⟨hxI, hxH⟩, fun hxS => hxB hxS.1⟩
  have hPart := card_sdiff_add_card_inter T S
  rw [hOutEq] at hPart
  change V.card + R.card = T.card at hPart
  have hT4 : T.card = 4 := hTight.1
  have hRPos : 0 < R.card := by
    by_contra! hn
    have hR0 : R.card = 0 := by omega
    have hV4 : V.card = 4 := by omega
    have hVeq : V = W := eq_of_subset_of_card_le inter_subset_right (by omega)
    have hWIn : W ⊆ I := by
      intro x hx
      exact (mem_inter.mp (hVeq.symm ▸ hx)).1
    have hWInd : G.IsIndepSet W := fun x hx y hy hxy hAdj => hI (hWIn hx) (hWIn hy) hxy hAdj
    obtain ⟨x, hxW⟩ := card_pos.mp (by omega : 0 < W.card)
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
    have hx9 := hTight.2.1 x (mem_inter.mpr ⟨hWIn hxW, hxH⟩)
    have hx8 := rank_twelve_eleven_three_unique_hub_no_a_independent_external_grade_le_eight c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hWInd hxW
    omega
  obtain ⟨a, haR⟩ := card_pos.mp hRPos
  have haT := (mem_inter.mp haR).1
  have haS := (mem_inter.mp haR).2
  have haI := (mem_inter.mp haT).1
  have ha9 := hTight.2.1 a haT
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have ha6 : spokes G H a = 6 := by
    rcases hTypes.1 a haS with hLeaf | hT <;> omega
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have haTwo : bareContacts G W a = 2 := by
    have hh := hCross.1 a haS
    change bareContacts G W a = 2 * (7 - spokes G H a) at hh
    omega
  have hBareOut : W.filter (Bare G a) ⊆ W \ I := by
    intro x hx
    have hxW := (mem_filter.mp hx).1
    have hax := (mem_filter.mp hx).2
    have hxI : x ∉ I := fun hxI => hI haI hxI hax.1.ne hax.1
    exact mem_sdiff.mpr ⟨hxW, hxI⟩
  have hO2 : 2 ≤ (W \ I).card := by
    have hh := card_le_card hBareOut
    change bareContacts G W a ≤ (W \ I).card at hh
    omega
  have hWV := card_sdiff_add_card_inter W I
  have he : W ∩ I = V := inter_comm W I
  rw [he] at hWV
  have hV2 : V.card ≤ 2 := by omega
  have hReq : R.card = 2 := by omega
  have hVeq : V.card = 2 := by omega
  exact ⟨hReq, hVeq⟩

#print axioms rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_two_old_two_external
end Erdos151.Order67
