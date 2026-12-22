import Order67ThirteenHighTwelveNoPNineMixedActive

/-! Two pairs would force every exterior center to be bare to all other centers. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
private theorem nine_mixed_two_pairs_one_leaf
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hM4 : (noPEightPairMembers G H).card = 4) :
    (noPMixedLeaves G H p).card = 1 := by
  have hPos := rank_twelve_no_p_nine_every_center_has_leaf ctx hH hAlpha hP h9 p
    (mem_sdiff.mpr ⟨hpH,fun h => hp8 (mem_filter.mp h).2⟩)
  obtain ⟨t,ht⟩ := card_pos.mp hPos
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
  have htp := flipBare (mem_filter.mp ht).2
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp.1
  have h := (K.leaf_count ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp).2.1
  omega

open Classical in
theorem rank_twelve_no_p_nine_two_eight_pairs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hM4 : (noPEightPairMembers G H).card = 4) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let M := noPEightPairMembers G H
  let L := noPMixedLeaves G H
  let I := noPEightIsolates G H
  have hX4 : X.card = 4 := by
    change (H \ U).card = 4
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 9 from h9,hH]
  have hXSp {p : Fin 67} (hp : p ∈ X) : spokes G H p ≠ 8 :=
    fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  have hL1 (p : Fin 67) (hp : p ∈ X) : (L p).card = 1 :=
    nine_mixed_two_pairs_one_leaf ctx hH hAlpha hP h9 (mem_sdiff.mp hp).1 (hXSp hp) hM4
  have hI1 : I.card = 1 := by
    have hSum := no_p_eight_spoke_high_partition ctx hH hAlpha hP
    change U.card = (∑ p ∈ X, (L p).card) + (noPEightPairMembers G H).card + I.card at hSum
    rw [sum_congr rfl hL1,sum_const,smul_eq_mul,hX4,show U.card = 9 from h9,hM4] at hSum
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [hI1]; decide : 0 < I.card)
  obtain ⟨hxU,hx0⟩ := mem_filter.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  have hNoX (q : Fin 67) (hq : q ∈ H) : x ∉ L q := by
    intro h
    have hPos : 0 < bareContacts G H x := card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,flipBare (mem_filter.mp h).2⟩⟩
    omega
  have hxM : x ∉ M := by
    intro h
    obtain ⟨y,hy,hxy⟩ := no_p_eight_pair_has_mate h
    have hPos : 0 < bareContacts G H x := card_pos.mpr
      ⟨y,mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,hxy⟩⟩
    omega
  have hB (q : Fin 67) (hq : q ∈ X) : bareDegree G q = 10 ∧ spokes G H q = 6 := by
    obtain ⟨t,ht⟩ := card_pos.mp (by rw [hL1 q hq]; decide : 0 < (L q).card)
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have htq := flipBare (mem_filter.mp ht).2
    have hqH := (mem_sdiff.mp hq).1
    obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hqH (hXSp hq) htq.1
    have h := (K.leaf_count ctx hH hAlpha hP h9 htH ht8 hqH (hXSp hq) htq).2.1
    let D := (U \ (L q ∪ M)) \ K.anchors
    change (L q).card + (noPEightPairMembers G H).card / 2 + D.card = 3 at h
    have hD0 : D.card = 0 := by have hh := hL1 q hq; omega
    have hxJ : x ∈ K.anchors := by
      by_contra hn
      have hMem : x ∈ D := mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hxU,fun h => (mem_union.mp h).elim (hNoX q hqH) hxM⟩,hn⟩
      exact (Nat.ne_of_gt (card_pos.mpr ⟨x,hMem⟩)) hD0
    have hPair := K.bare_edge_selected_pair_grade ctx hH hAlpha hP h9 hqH (hXSp hq) htq
      (mem_inter.mpr ⟨hxJ,hxH⟩) (fun h => hXSp hq (h ▸ hx8))
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
    obtain ⟨hLo,hHi,hC⟩ := K.exterior_grade_cap ctx hH hAlpha hP h9 hqH (hXSp hq)
    omega
  have hComplete (q r : Fin 67) (hq : q ∈ X) (hr : r ∈ X) (hqr : q ≠ r) : Bare G q r := by
    obtain ⟨hGrade,hSp⟩ := hB q hq
    obtain ⟨hSum,hEq⟩ := bare_row_cut (G := G) (H := H) q
    have hPart := bareContacts_partition (G := G) (I := H) (H := U) q
    rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at hPart
    change bareContacts G X q + bareContacts G U q = bareContacts G H q at hPart
    have hL := hL1 q hq
    change bareContacts G U q = 1 at hL
    have hC : bareContacts G X q = 3 := by omega
    have hSub : X.filter (Bare G q) ⊆ X.erase q := fun z hz =>
      mem_erase.mpr ⟨(mem_filter.mp hz).2.1.ne.symm,(mem_filter.mp hz).1⟩
    have hE : X.filter (Bare G q) = X.erase q := by
      apply eq_of_subset_of_card_le hSub
      rw [card_erase_of_mem hq,hX4,show (X.filter (Bare G q)).card = 3 from hC]
    exact (mem_filter.mp (hE.symm ▸ mem_erase.mpr ⟨hqr.symm,hr⟩)).2
  obtain ⟨p,hp⟩ := card_pos.mp (by rw [hX4]; decide : 0 < X.card)
  obtain ⟨q,hq,hqp⟩ := exists_mem_ne (by rw [hX4]; decide : 1 < X.card) p
  have hR : ((X.erase p).erase q).card = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hqp,hq⟩),card_erase_of_mem hp,hX4]
  obtain ⟨r,hr⟩ := card_pos.mp (by rw [hR]; decide : 0 < ((X.erase p).erase q).card)
  obtain ⟨hrq,hrP⟩ := mem_erase.mp hr
  obtain ⟨hrp,hrX⟩ := mem_erase.mp hrP
  exact (hComplete p q hp hq hqp.symm).2 ⟨r,(hComplete r p hrX hp hrp).1,(hComplete r q hrX hq hrq).1⟩

#print axioms rank_twelve_no_p_nine_two_eight_pairs_impossible
end Erdos151.Order67
