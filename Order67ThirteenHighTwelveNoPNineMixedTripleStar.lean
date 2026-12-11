import Order67ThirteenHighTwelveNoPNineMixedActive
import Order67ThirteenHighTwelveNoPNineMixedDiscarded

/-! Without pairs or isolates, the four stars consist of one triple and three doubles. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_nine_triple_star_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hM0 : (noPEightPairMembers G H).card = 0) (hI0 : (noPEightIsolates G H).card = 0) :
    let X := H \ H.filter (fun x => spokes G H x = 8)
    let L := noPMixedLeaves G H
    X.card = 4 ∧ ∃ w ∈ X, (L w).card = 3 ∧ ∀ q ∈ X.erase w, (L q).card = 2 := by
  intro X L
  let S := X.filter (fun q => (L q).card = 3)
  have hX4 : X.card = 4 := by
    change (H \ H.filter (fun x => spokes G H x = 8)).card = 4
    rw [card_sdiff_of_subset (filter_subset _ _),h9,hH]
  have hType (p : Fin 67) (hp : p ∈ X) : (L p).card = 2 ∨ (L p).card = 3 := by
    have hPos : 0 < (L p).card := rank_twelve_no_p_nine_every_center_has_leaf ctx hH hAlpha hP h9 p hp
    obtain ⟨t,ht⟩ := card_pos.mp hPos
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have htp := flipBare (mem_filter.mp ht).2
    obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
    have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
    obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp.1
    obtain ⟨hD,h,_⟩ := K.leaf_count ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp
    change (L p).card + (noPEightPairMembers G H).card / 2 + _ = 3 at h
    omega
  have hEach (p : Fin 67) (hp : p ∈ X) : (L p).card = 2 + if p ∈ S then 1 else 0 := by
    rcases hType p hp with h | h
    · rw [if_neg (show p ∉ S from fun hm => by have hh := (mem_filter.mp hm).2; omega),h]
    · rw [if_pos (show p ∈ S from mem_filter.mpr ⟨hp,h⟩),h]
  have hSum := sum_congr (f := fun p => (L p).card) rfl hEach
  have hS : (∑ p ∈ X, if p ∈ S then (1 : ℕ) else 0) = S.card := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (show S ⊆ X from filter_subset _ _)]
    rfl
  rw [sum_add_distrib,hS,sum_const,smul_eq_mul,hX4] at hSum
  have hPartition := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change (H.filter fun x => spokes G H x = 8).card = (∑ p ∈ X, (L p).card) + _ + _ at hPartition
  rw [h9,hM0,hI0] at hPartition
  have hOne : S.card = 1 := by omega
  obtain ⟨w,hw⟩ := card_eq_one.mp hOne
  obtain ⟨hwX,hw3⟩ := mem_filter.mp (hw.symm ▸ mem_singleton_self w)
  refine ⟨hX4,w,hwX,hw3,?_⟩
  intro q hq
  obtain ⟨hqw,hqX⟩ := mem_erase.mp hq
  exact (hType q hqX).resolve_right (fun h => hqw (mem_singleton.mp (hw ▸
    (show q ∈ S from mem_filter.mpr ⟨hqX,h⟩))))

#print axioms rank_twelve_no_p_nine_triple_star_profile

open Classical in
theorem NineMixedProbe.selects_double_leaves_of_other_center
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p q : Fin 67}
    (K : NineMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8) (hqp : q ≠ p)
    (huL : u ∈ noPMixedLeaves G H p) (hQ2 : (noPMixedLeaves G H q).card = 2)
    (hNo : ¬ Bare G q p) : noPMixedLeaves G H q ⊆ K.anchors := by
  intro t ht
  by_contra hn
  have ⟨htO,htShort⟩ := K.omitted_other_leaf_short ctx hH hAlpha hP hpH hqH hq8 hqp huL ht hn
  have ht8 := (mem_filter.mp (mem_filter.mp ht).1).2
  have hu8 := (mem_filter.mp (mem_filter.mp huL).1).2
  have hqO : q ∈ (H \ K.anchors).erase u := mem_erase.mpr
    ⟨fun h => hq8 (h.symm ▸ hu8),mem_sdiff.mpr ⟨hqH,K.other_exterior_omitted hqH hq8 hqp⟩⟩
  have hCol := K.exterior_column hpH hp8 q
  rw [if_neg hNo,add_zero] at hCol
  have hRem : 0 < (noPMixedLeaves G H q \ K.anchors).card := card_pos.mpr ⟨t,mem_sdiff.mpr ⟨ht,hn⟩⟩
  have hSplit := card_sdiff_add_card_inter (noPMixedLeaves G H q) K.anchors
  rw [inter_comm,hQ2] at hSplit
  have hqShort : 0 < nineMixedShortage G H K.anchors q := by
    simp only [nineMixedShortage,if_neg hq8]
    omega
  exact K.no_two_short_columns htO hqO (fun h => hq8 (h.symm ▸ ht8)) htShort hqShort

#print axioms NineMixedProbe.selects_double_leaves_of_other_center

open Classical in
theorem rank_twelve_no_p_nine_triple_star_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hM0 : (noPEightPairMembers G H).card = 0) :
    let X := H \ H.filter (fun x => spokes G H x = 8)
    let L := noPMixedLeaves G H
    w ∈ X → (L w).card = 3 → (∀ q ∈ X.erase w, (L q).card = 2) →
      (∀ q ∈ X.erase w, H.filter (Bare G q) = L q ∧ bareDegree G q = 9) ∧ bareDegree G w = 9 := by
  intro X L hw hw3 hL
  let U := H.filter fun x => spokes G H x = 8
  have hExt {x : Fin 67} (hx : x ∈ X) : spokes G H x ≠ 8 :=
    fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have hRows (q : Fin 67) (hq : q ∈ X.erase w) : H.filter (Bare G q) = L q ∧ bareDegree G q = 9 := by
    have hqX := mem_of_mem_erase hq
    have hqH := (mem_sdiff.mp hqX).1
    have hq8 := hExt hqX
    obtain ⟨t,ht⟩ := card_pos.mp (by rw [hL q hq]; decide : 0 < (L q).card)
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have htq := flipBare (mem_filter.mp ht).2
    obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hqH hq8 htq.1
    obtain ⟨_,hEq,hDef⟩ := K.leaf_count ctx hH hAlpha hP h9 htH ht8 hqH hq8 htq
    let D := (U \ (L q ∪ noPEightPairMembers G H)) \ K.anchors
    change (L q).card + (noPEightPairMembers G H).card / 2 + D.card = 3 at hEq
    have hD : D.Nonempty := card_pos.mp (by have h := hL q hq; omega)
    have hLo := hDef hD
    have hCap := (K.exterior_grade_cap ctx hH hAlpha hP h9 hqH hq8).2
    exact no_p_seven_spoke_two_leaf_row (by omega) (by omega) (hL q hq)
  refine ⟨hRows,?_⟩
  obtain ⟨z,hz⟩ := card_pos.mp (by rw [hw3]; decide : 0 < (L w).card)
  obtain ⟨hzH,hz8⟩ := mem_filter.mp (mem_filter.mp hz).1
  have hzw := flipBare (mem_filter.mp hz).2
  have hwH := (mem_sdiff.mp hw).1
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 hzH hz8 hwH (hExt hw) hzw.1
  obtain ⟨hLo,hHi,hCap⟩ := K.exterior_grade_cap ctx hH hAlpha hP h9 hwH (hExt hw)
  have hX0 : X.filter (Bare G w) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro q hq hwq
    have hqW : q ∈ X.erase w := mem_erase.mpr ⟨hwq.1.ne.symm,hq⟩
    have hwM : w ∈ H.filter (Bare G q) := mem_filter.mpr ⟨hwH,flipBare hwq⟩
    have h := (hRows q hqW).1 ▸ hwM
    exact (hExt hw) (mem_filter.mp (mem_filter.mp h).1).2
  have hPart := bareContacts_partition (G := G) (I := H) (H := U) w
  rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at hPart
  change (X.filter (Bare G w)).card + (L w).card = bareContacts G H w at hPart
  rw [hX0,card_empty,hw3] at hPart
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) w
  omega

#print axioms rank_twelve_no_p_nine_triple_star_rows
end Erdos151.Order67
