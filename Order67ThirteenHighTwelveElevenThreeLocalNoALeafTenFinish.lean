import Order67ThirteenHighTwelveElevenThreeLocalNoALeafTenTwoTwo

/-! The final two-old/two-external near-ten profile is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 5 ≤ bareContacts G (I \ H) q) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := I ∩ H
  let R := T ∩ S
  let V := I ∩ W
  let O := W \ I
  have hTight := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_tight c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7 hI hI10 hWidth hRet
  have hTwo := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_two_old_two_external c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7 hI hI10 hWidth hRet
  have hR2 : R.card = 2 := hTwo.1
  have hV2 : V.card = 2 := hTwo.2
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
  have hO2 : O.card = 2 := by
    have hh := card_sdiff_add_card_inter W I
    have he : W ∩ I = V := inter_comm W I
    rw [he] at hh
    change O.card + V.card = W.card at hh
    omega
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have hCross := rank_twelve_eleven_three_local_row_without_nine_seven_exact_crossings c hH hAlpha hSpokes
    huH hu11 hu3 hNoA
  have hOldToO : ∀ a ∈ R, ∀ x ∈ O, Bare G a x := by
    intro a haR x hxO
    have haT := (mem_inter.mp haR).1
    have haS := (mem_inter.mp haR).2
    have haI := (mem_inter.mp haT).1
    have ha9 := hTight.2.1 a haT
    have ha6 : spokes G H a = 6 := by
      rcases hTypes.1 a haS with hLeaf | hOld <;> omega
    have haTwo : bareContacts G W a = 2 := by
      have hh := hCross.1 a haS
      change bareContacts G W a = 2 * (7 - spokes G H a) at hh
      omega
    have hs : W.filter (Bare G a) ⊆ O := by
      intro y hy
      have hyW := (mem_filter.mp hy).1
      have hay := (mem_filter.mp hy).2
      have hyI : y ∉ I := fun hyI => hI haI hyI hay.1.ne hay.1
      exact mem_sdiff.mpr ⟨hyW, hyI⟩
    have he : W.filter (Bare G a) = O := eq_of_subset_of_card_le hs (by
      change O.card ≤ bareContacts G W a
      omega)
    exact (mem_filter.mp (he.symm ▸ hxO)).2
  obtain ⟨v, hvV⟩ := card_pos.mp (by omega : 0 < V.card)
  have hvI := (mem_inter.mp hvV).1
  have hvW := (mem_inter.mp hvV).2
  have hvH := (mem_sdiff.mp (mem_of_mem_erase hvW)).1
  have hvB := (mem_sdiff.mp (mem_of_mem_erase hvW)).2
  have hv9 := hTight.2.1 v (mem_inter.mpr ⟨hvI, hvH⟩)
  have hvCap := hSpokes v hvH
  have hvNot7 : spokes G H v ≠ 7 := fun he =>
    rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_nine_seven c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hvW hv9 he
  have hvHigh3 : 3 ≤ bareContacts G H v := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    have hc2 := (bare_row_cut (G := G) (H := H) v).2
    change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hc
    change (bareRow G v ∩ H).card = bareContacts G H v at hc2
    omega
  have hvOld2 : bareContacts G S v = 2 := hCross.2 v hvW
  have hPart := bareContacts_partition (I := H) (H := B) (G := G) v
  have he : H ∩ B = S := inter_comm H B
  rw [he] at hPart
  have hOuter : 1 ≤ bareContacts G (H \ B) v := by omega
  have hOuterSub : (H \ B).filter (Bare G v) ⊆ W.filter (Bare G v) := by
    intro x hx
    have hxOut := (mem_filter.mp hx).1
    have hvx := (mem_filter.mp hx).2
    have hxu : x ≠ u := by
      intro he
      subst x
      exact hvB (mem_filter.mpr ⟨mem_univ _, ⟨hvx.1.symm, fun ⟨a, hua, hva⟩ => hvx.2 ⟨a, hva, hua⟩⟩⟩)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxu, hxOut⟩, hvx⟩
  have hWPos : 1 ≤ bareContacts G W v := by
    have hh := card_le_card hOuterSub
    change bareContacts G (H \ B) v ≤ bareContacts G W v at hh
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (by change 0 < bareContacts G W v; omega)
  have hxW := (mem_filter.mp hx).1
  have hvx := (mem_filter.mp hx).2
  have hxI : x ∉ I := fun hxI => hI hvI hxI hvx.1.ne hvx.1
  have hxO : x ∈ O := mem_sdiff.mpr ⟨hxW, hxI⟩
  have hxq : x ≠ q := by
    intro he
    subst x
    exact (mem_sdiff.mp (mem_of_mem_erase hxW)).2 (mem_inter.mp hqS).1
  have hxCap := hTight.2.2 x hxI hxq
  have hSub : insert v R ⊆ I.filter (Bare G x) := by
    intro y hy
    simp only [mem_insert] at hy
    rcases hy with rfl | hyR
    · exact mem_filter.mpr ⟨hvI, ⟨hvx.1.symm, fun ⟨a, hxa, hva⟩ => hvx.2 ⟨a, hva, hxa⟩⟩⟩
    · have hyT := (mem_inter.mp hyR).1
      have hyI := (mem_inter.mp hyT).1
      have hyx := hOldToO y hyR x hxO
      exact mem_filter.mpr ⟨hyI, ⟨hyx.1.symm, fun ⟨a, hxa, hya⟩ => hyx.2 ⟨a, hya, hxa⟩⟩⟩
  have hvR : v ∉ R := by
    intro hvR
    exact hvB (mem_inter.mp (mem_inter.mp hvR).2).1
  have hh := card_le_card hSub
  rw [card_insert_of_notMem hvR, hR2] at hh
  change 3 ≤ bareContacts G I x at hh
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_impossible
end Erdos151.Order67
