import Order67ThirteenHighTwelveNoPMixedHighPartition
import Order67ThirteenHighTwelveNoPNineMixedLabels
import Order67ThirteenHighTwelveNoPNineMixedEightEdges

/-! Losing the only inactive center would consume every mixed probe's entire budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem NineMixedProbe.passive_center_short
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p q : Fin 67}
    (K : NineMixedProbe G H u p) (hu8 : spokes G H u = 8)
    (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8) (hqp : q ≠ p)
    (hEmpty : (noPMixedLeaves G H q).card = 0) :
    q ∈ (H \ K.anchors).erase u ∧ 0 < nineMixedShortage G H K.anchors q := by
  have hNonleaf (x : Fin 67) (hxH : x ∈ H) (hx8 : spokes G H x = 8) : ¬ Bare G x q := by
    intro h
    have hPos : 0 < (noPMixedLeaves G H q).card := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hxH,hx8⟩,flipBare h⟩⟩
    omega
  exact ⟨mem_erase.mpr ⟨fun h => hq8 (h.symm ▸ hu8),mem_sdiff.mpr ⟨hqH,K.other_exterior_omitted hqH hq8 hqp⟩⟩,
    K.exterior_without_bare_leaf_is_short hq8 hNonleaf⟩

open Classical in
theorem NineMixedProbe.probe_with_passive_center
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p q : Fin 67}
    (K : NineMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hqH : q ∈ H) (hq8 : spokes G H q ≠ 8) (hqp : q ≠ p)
    (hEmpty : (noPMixedLeaves G H q).card = 0) :
    (noPEightIsolates G H).card = 0 ∧ (noPMixedLeaves G H p).card + (noPEightPairMembers G H).card / 2 = 3 ∧
      (noPMixedLeaves G H p).card ≤ 2 := by
  obtain ⟨hqO,hqShort⟩ := K.passive_center_short hu8 hqH hq8 hqp hEmpty
  have ⟨hpLo,_,hFull⟩ := K.shortage_consumes_budget hqO hqShort
  have hpCap := (K.exterior_grade_cap ctx hH hAlpha hP h9 hpH hp8).2
  have hp7 : spokes G H p = 7 := by omega
  have hp9 : bareDegree G p ≤ 9 := by omega
  let U := H.filter fun x => spokes G H x = 8
  let M := noPEightPairMembers G H
  let L := noPMixedLeaves G H p
  let D := (U \ (L ∪ M)) \ K.anchors
  have huL : u ∈ L := mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hup⟩
  have hD0 : D.card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxS,hxJ⟩ := mem_sdiff.mp hx
    obtain ⟨hxU,hxOther⟩ := mem_sdiff.mp hxS
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    have hxL : x ∉ L := fun h => hxOther (mem_union_left _ h)
    have hxM : x ∉ M := fun h => hxOther (mem_union_right _ h)
    have hxO : x ∈ (H \ K.anchors).erase u := mem_erase.mpr
      ⟨fun h => hxL (h.symm ▸ huL),mem_sdiff.mpr ⟨hxH,hxJ⟩⟩
    exact (Nat.ne_of_gt (K.other_omitted_eight_is_short hxU hxL hxM)) (hFull x hxO (fun h => hq8 (h ▸ hx8)))
  have hCount := (K.leaf_count ctx hH hAlpha hP h9 huH hu8 hpH hp8 hup).2.1
  change L.card + M.card / 2 + D.card = 3 at hCount
  have hLC := card_le_card (filter_subset_filter (Bare G p) (show U ⊆ H from filter_subset _ _))
  change L.card ≤ bareContacts G H p at hLC
  obtain ⟨hAddP,hEqP⟩ := bare_row_cut (G := G) (H := H) p
  change (noPEightIsolates G H).card = 0 ∧ L.card + M.card / 2 = 3 ∧ L.card ≤ 2
  refine ⟨?_,by omega,by omega⟩
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxU,hx0⟩ := mem_filter.mp hx
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  have hxNotU : x ≠ u := fun he => by
    have hPos : 0 < bareContacts G H x := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpH,he.symm ▸ hup⟩⟩
    omega
  have hxJ : x ∈ K.anchors := by
    by_contra hn
    have hxO : x ∈ (H \ K.anchors).erase u := mem_erase.mpr ⟨hxNotU,mem_sdiff.mpr ⟨hxH,hn⟩⟩
    exact (Nat.ne_of_gt (K.zero_high_contacts_short hx0)) (hFull x hxO (fun h => hq8 (h ▸ hx8)))
  obtain ⟨hAddX,hEqX⟩ := bare_row_cut (G := G) (H := H) x
  have hAtLeast := K.bare_edge_selected_pair_grade ctx hH hAlpha hP h9 hpH hp8 hup
    (mem_inter.mpr ⟨hxJ,hxH⟩) (fun h => hp8 (h ▸ hx8))
  omega

#print axioms NineMixedProbe.probe_with_passive_center

open Classical in
theorem rank_twelve_no_p_nine_every_center_has_leaf
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9) :
    ∀ q ∈ H \ H.filter (fun x => spokes G H x = 8), 0 < (noPMixedLeaves G H q).card := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := noPMixedLeaves G H
  let M := noPEightPairMembers G H
  let m := M.card / 2
  let I := noPEightIsolates G H
  let F := X.filter (fun q => (L q).card = 0)
  have hx4 : X.card = 4 := by
    change (H \ U).card = 4
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 9 from h9,hH]
  obtain ⟨u,huH,hu8,p,hpH,hp8,hup⟩ := rank_twelve_no_p_nine_has_mixed_edge ctx hH hAlpha hP h9
  have hupB := rank_twelve_no_p_nine_mixed_bare ctx hH hAlpha hP h9 huH hu8 hpH hp8 hup
  have hUp : u ∈ L p := mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hupB⟩
  have hpPos : 0 < (L p).card := card_pos.mpr ⟨u,hUp⟩
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 huH hu8 hpH hp8 hup
  have hEven := K.pair_member_count ctx hH hAlpha hP huH hu8 hpH hp8 hupB
  change M.card = 2 * (K.anchors ∩ M).card at hEven
  have hm : M.card = 2 * m := by
    change M.card = 2 * (M.card / 2)
    omega
  have hShort (q : Fin 67) (hq : q ∈ F) : q ∈ (H \ K.anchors).erase u ∧ 0 < nineMixedShortage G H K.anchors q := by
    obtain ⟨hqX,hqZero⟩ := mem_filter.mp hq
    obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hqX
    have hq8 : spokes G H q ≠ 8 := fun h => hqU (mem_filter.mpr ⟨hqH,h⟩)
    have hqp : q ≠ p := fun h => (Nat.ne_of_gt hpPos) (h ▸ hqZero)
    exact K.passive_center_short hu8 hqH hq8 hqp hqZero
  intro q hq
  change q ∈ X at hq
  by_contra hn
  have hqZero : (L q).card = 0 := by change ¬ 0 < (L q).card at hn; omega
  have hqF : q ∈ F := mem_filter.mpr ⟨hq,hqZero⟩
  have hJust : F = {q} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hqF)
    intro r hrF
    apply mem_singleton.mpr
    by_contra hn
    exact K.no_two_short_columns (hShort q hqF).1 (hShort r hrF).1 hn (hShort q hqF).2 (hShort r hrF).2
  obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hq
  have hq8 : spokes G H q ≠ 8 := fun h => hqU (mem_filter.mpr ⟨hqH,h⟩)
  have hqp : q ≠ p := fun h => (Nat.ne_of_gt hpPos) (h ▸ hqZero)
  obtain ⟨hI0,hOwn,hOwnCap⟩ := K.probe_with_passive_center ctx hH hAlpha hP h9 huH hu8 hpH hp8 hupB hqH hq8 hqp hqZero
  change I.card = 0 at hI0
  change (L p).card + m = 3 at hOwn
  change (L p).card ≤ 2 at hOwnCap
  have hRest (r : Fin 67) (hr : r ∈ X.erase q) : (L r).card = 3 - m := by
    obtain ⟨hrq,hrX⟩ := mem_erase.mp hr
    obtain ⟨hrH,hrU⟩ := mem_sdiff.mp hrX
    have hr8 : spokes G H r ≠ 8 := fun h => hrU (mem_filter.mpr ⟨hrH,h⟩)
    have hrPos : 0 < (L r).card := by
      by_contra h
      exact hrq (mem_singleton.mp (hJust ▸ (show r ∈ F from mem_filter.mpr ⟨hrX,by omega⟩)))
    obtain ⟨t,ht⟩ := card_pos.mp hrPos
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_filter.mp ht).1
    have htr := flipBare (mem_filter.mp ht).2
    obtain ⟨T⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hrH hr8 htr.1
    have hh := (T.probe_with_passive_center ctx hH hAlpha hP h9 htH ht8 hrH hr8 htr hqH hq8 hrq.symm hqZero).2.1
    change (L r).card + m = 3 at hh
    omega
  have hTotal := no_p_eight_spoke_high_partition ctx hH hAlpha hP
  change U.card = (∑ r ∈ X, (L r).card) + M.card + I.card at hTotal
  have hSplit := sum_erase_add X (fun r => (L r).card) hq
  rw [sum_congr rfl hRest,sum_const,smul_eq_mul,card_erase_of_mem hq,hx4,hqZero] at hSplit
  rw [show U.card = 9 from h9,hm,hI0] at hTotal
  omega

#print axioms rank_twelve_no_p_nine_every_center_has_leaf
end Erdos151.Order67
