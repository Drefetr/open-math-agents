import Order67ThirteenHighTwelveNoPNineMixedOnePair

/-! The one-leaf center must link to the center whose leaf its terminal omits. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem NineMixedProbe.one_pair_leaf_omission
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {t p : Fin 67}
    (K : NineMixedProbe G H t p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (htH : t ∈ H) (ht8 : spokes G H t = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (htp : Bare G t p)
    (hp1 : (noPMixedLeaves G H p).card = 1) (hM2 : (noPEightPairMembers G H).card = 2)
    (hI0 : (noPEightIsolates G H).card = 0) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    let M := noPEightPairMembers G H
    (∀ w ∈ X.erase p, (L w).card = 2) →
    ∃ w ∈ X.erase p, ∃ x ∈ L w,
      ((U \ (L p ∪ M)) \ K.anchors) = {x} ∧ H.filter (Bare G p) = insert w (L p) := by
  intro U X L M hL
  let D := (U \ (L p ∪ M)) \ K.anchors
  have hCount := (K.leaf_count ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp).2.1
  change (L p).card + M.card / 2 + D.card = 3 at hCount
  change (L p).card = 1 at hp1
  change M.card = 2 at hM2
  have hD1 : D.card = 1 := by omega
  obtain ⟨x,hD⟩ := card_eq_one.mp hD1
  have hxD : x ∈ D := hD.symm ▸ mem_singleton_self x
  obtain ⟨hxS,hxJ⟩ := mem_sdiff.mp hxD
  obtain ⟨hxU,hxElse⟩ := mem_sdiff.mp hxS
  have hxM : x ∉ M := fun h => hxElse (mem_union_right _ h)
  have hxP : x ∉ L p := fun h => hxElse (mem_union_left _ h)
  have hxPos : 0 < bareContacts G H x := by
    by_contra hn
    have hxI : x ∈ noPEightIsolates G H := mem_filter.mpr ⟨hxU,by omega⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨x,hxI⟩)) hI0
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (H.filter (Bare G x)).card from hxPos)
  obtain ⟨hwH,hxw⟩ := mem_filter.mp hw
  have hwU : w ∉ U := fun h => hxM (mem_filter.mpr ⟨hxU,card_pos.mpr ⟨w,mem_filter.mpr ⟨h,hxw⟩⟩⟩)
  have hwX : w ∈ X := mem_sdiff.mpr ⟨hwH,hwU⟩
  have hw8 : spokes G H w ≠ 8 := fun h => hwU (mem_filter.mpr ⟨hwH,h⟩)
  have hxW : x ∈ L w := mem_filter.mpr ⟨hxU,flipBare hxw⟩
  have hwp : w ≠ p := fun h => hxP (h ▸ hxW)
  have hwE : w ∈ X.erase p := mem_erase.mpr ⟨hwp,hwX⟩
  have htL : t ∈ L p := mem_filter.mpr ⟨mem_filter.mpr ⟨htH,ht8⟩,flipBare htp⟩
  obtain ⟨hxO,hxShort⟩ := K.omitted_other_leaf_short ctx hH hAlpha hP hpH hwH hw8 hwp htL hxW hxJ
  have hwO : w ∈ (H \ K.anchors).erase t := mem_erase.mpr
    ⟨fun h => hw8 (h.symm ▸ ht8),mem_sdiff.mpr ⟨hwH,K.other_exterior_omitted hwH hw8 hwp⟩⟩
  have hwFull := (K.shortage_consumes_budget hxO hxShort).2.2 w hwO (fun h => hw8 (h.symm ▸ (mem_filter.mp hxU).2))
  simp only [nineMixedShortage,if_neg hw8] at hwFull
  have hCol := K.exterior_column hpH hp8 w
  have hSelect := card_sdiff_add_card_inter (L w) K.anchors
  rw [inter_comm,hL w hwE] at hSelect
  have hPos : 0 < (L w \ K.anchors).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hxW,hxJ⟩⟩
  have hLink : Bare G w p := by
    by_contra h
    rw [if_neg h,add_zero] at hCol
    change bareContacts G (K.anchors ∩ H) w = (K.anchors ∩ L w).card at hCol
    omega
  obtain ⟨hp7,hp9⟩ := K.one_leaf_one_pair_label ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp hp1 hM2
  exact ⟨w,hwE,x,hxW,hD,no_p_seven_spoke_one_leaf_exterior_row hp7 hp9 hp1 hwH hw8 (flipBare hLink)⟩

#print axioms NineMixedProbe.one_pair_leaf_omission

open Classical in
theorem rank_twelve_no_p_nine_one_pair_link_grade_caps
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9) :
    let X := H \ H.filter (fun x => spokes G H x = 8)
    let L := noPMixedLeaves G H
    p ∈ X → w ∈ X.erase p → (L p).card = 1 → bareDegree G p ≤ 9 →
    (∀ q ∈ X.erase p, (L q).card = 2) → H.filter (Bare G p) = insert w (L p) →
    ∀ q ∈ X, bareDegree G q ≤ 9 := by
  intro X L hp hw hp1 hp9 hL hpRow q hq
  let U := H.filter fun x => spokes G H x = 8
  have hXSp {a : Fin 67} (ha : a ∈ X) : spokes G H a ≠ 8 :=
    fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
  have hpH := (mem_sdiff.mp hp).1
  have hp8 := hXSp hp
  have hwp := (mem_erase.mp hw).1
  have hwX := mem_of_mem_erase hw
  have hwH := (mem_sdiff.mp hwX).1
  have hw8 := hXSp hwX
  have hRows (a : Fin 67) (ha : a ∈ X.erase p) (haw : a ≠ w) :
      H.filter (Bare G a) = L a ∧ bareDegree G a = 9 := by
    have haX := mem_of_mem_erase ha
    have haH := (mem_sdiff.mp haX).1
    have ha8 := hXSp haX
    have hap := (mem_erase.mp ha).1
    obtain ⟨t,ht⟩ := card_pos.mp (by rw [hL a ha]; decide : 0 < (L a).card)
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have hta := flipBare (mem_filter.mp ht).2
    obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 haH ha8 hta.1
    have hNo : ¬ Bare G p a := by
      intro h
      rcases mem_insert.mp (hpRow ▸ (show a ∈ H.filter (Bare G p) from mem_filter.mpr ⟨haH,h⟩)) with he | haL
      · exact haw he
      · exact ha8 (mem_filter.mp (mem_filter.mp haL).1).2
    have hpO : p ∈ (H \ K.anchors).erase t := mem_erase.mpr
      ⟨fun h => hp8 (h.symm ▸ ht8),mem_sdiff.mpr ⟨hpH,K.other_exterior_omitted hpH hp8 hap.symm⟩⟩
    have hCol := K.exterior_column haH ha8 p
    rw [if_neg hNo,add_zero] at hCol
    change bareContacts G (K.anchors ∩ H) p = (K.anchors ∩ L p).card at hCol
    have hCap := card_le_card (show K.anchors ∩ L p ⊆ L p from inter_subset_right)
    have hShort : 0 < nineMixedShortage G H K.anchors p := by
      simp only [nineMixedShortage,if_neg hp8]
      omega
    have haLo := (K.shortage_consumes_budget hpO hShort).1
    have haCap := (K.exterior_grade_cap ctx hH hAlpha hP h9 haH ha8).2
    exact no_p_seven_spoke_two_leaf_row (by omega) (by omega) (hL a ha)
  by_cases hqp : q = p
  · exact hqp.symm ▸ hp9
  by_cases hqw : q = w
  · subst q
    have hpW : Bare G p w := (mem_filter.mp (hpRow.symm ▸ mem_insert_self _ _)).2
    have hWrow : X.filter (Bare G w) = {p} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_filter.mpr ⟨hp,flipBare hpW⟩))
      intro a ha
      obtain ⟨haX,hwa⟩ := mem_filter.mp ha
      apply mem_singleton.mpr
      by_contra hap
      have hRow := (hRows a (mem_erase.mpr ⟨hap,haX⟩) hwa.1.ne.symm).1
      have hW : w ∈ H.filter (Bare G a) := mem_filter.mpr ⟨hwH,flipBare hwa⟩
      have hwL : w ∈ L a := hRow ▸ hW
      exact hw8 (mem_filter.mp (mem_filter.mp hwL).1).2
    have hX1 : bareContacts G X w = 1 := by
      change (X.filter (Bare G w)).card = 1
      rw [hWrow,card_singleton]
    have hPart := bareContacts_partition (G := G) (I := H) (H := U) w
    rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at hPart
    change bareContacts G X w + (L w).card = bareContacts G H w at hPart
    rw [hX1,hL w hw] at hPart
    obtain ⟨t,ht⟩ := card_pos.mp (by rw [hL w hw]; decide : 0 < (L w).card)
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have htw := flipBare (mem_filter.mp ht).2
    obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hwH hw8 htw.1
    obtain ⟨hLo,hHi,hC⟩ := K.exterior_grade_cap ctx hH hAlpha hP h9 hwH hw8
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) w
    omega
  · exact (hRows q (mem_erase.mpr ⟨hqp,hq⟩) hqw).2.le

#print axioms rank_twelve_no_p_nine_one_pair_link_grade_caps
end Erdos151.Order67
