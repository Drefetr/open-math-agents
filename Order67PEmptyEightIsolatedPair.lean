import Order67PEmptyEightIsolatedNear

/-! Excluding the pair of degree-nine centres in the isolated case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent
  omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
private theorem isolated_raw_deficit
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) :
    (∑ x ∈ J, bareDegree G x) ≤
      5 * J.card + 3 * (J ∩ H).card + ∑ x ∈ J ∩ H, (7 - spokes G H x) := by
  have hGrade := noP_eight_isolated_bare_degree_le_nine
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  have hEach (x : Fin 67) (hx : x ∈ J ∩ H) :
      bareDegree G x ≤ 8 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    have hSp := hSpokes x hxH
    by_cases hx7 : spokes G H x = 7
    · have := noP_eight_isolated_seven_spoke_degree_le_eight
        hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hxH hx7
      omega
    by_cases hx8 : spokes G H x = 8
    · have hZero : bareContacts G H x = 0 := by
        apply card_eq_zero.mpr
        exact eq_empty_iff_forall_notMem.mpr (fun y hy =>
          hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1)
      have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
      omega
    · have := hGrade x
      omega
  let c : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
  have hRaw := c.raw_partition_bound J
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hSum
  have hPart := card_sdiff_add_card_inter J H
  omega

open Classical in
theorem noP_eight_isolated_common_hubs_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {p q : Fin 67} (hp : p ∈ H) (hq : q ∈ H) (hpq : p ≠ q)
    (hp9 : bareDegree G p = 9) (hp6 : spokes G H p = 6)
    (hCommon : H.filter (Bare G p) = H.filter (Bare G q)) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G p
  let L := A \ H
  have hU : U.card = 8 := hCount
  have hA : A.card = 9 := (bare_row_card p).trans hp9
  have hHigh3 : (A ∩ H).card = 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change (A ∩ H).card + spokes G H p = bareDegree G p at hCut
    omega
  have hL : L.card = 6 := by
    have hPart := card_sdiff_add_card_inter A H
    change (A \ H).card = 6
    omega
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements
    (bare_row_independent (G := G) p)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let S := J ∩ H
  let M := (A ∩ H) ∩ J
  let r := bareContacts G (J \ H) p
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  have hRetain : 6 ≤ r + m := by
    have hLoss : (L \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : L ⊆ A))).trans hLost
    have hPart := card_sdiff_add_card_inter L J
    have hSub : L ∩ J ⊆ (J \ H).filter (Bare G p) := by
      intro x hx
      obtain ⟨hxL,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxL
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (L ∩ J).card ≤ r := card_le_card hSub
    omega
  have hAU : Disjoint A U := disjoint_left.mpr fun x hxA hxU =>
    hIso x (mem_filter.mp hxU).1 (mem_filter.mp hxU).2 p hp (mem_filter.mp hxA).2.1.symm
  have hNew : J ∩ U ⊆ J \ A := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1,fun hxA =>
      disjoint_left.mp hAU hxA (mem_inter.mp hx).2⟩
  have hK : k ≤ 2 * m := (card_le_card hNew).trans hGain
  have hk8 : k ≤ 8 := (card_le_card inter_subset_right).trans_eq hU
  have hpJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hMark := noP_eight_isolated_marked_X_budget hG hNo14 hH hLow hSpokes hAlpha
    hP hCount hIso hJ hp (by omega : spokes G H p ≠ 8) hpJ
  change effective G J + r + δ ≤ 5 * J.card + 10 + 3 * k at hMark
  have hRow : A ∩ J = J.filter (Bare G p) := by
    ext x
    simp only [A,bareRow,mem_inter,mem_filter,mem_univ,true_and,and_comm]
  have hRowLow : (A ∩ J) \ H = (J \ H).filter (Bare G p) := by
    rw [hRow]
    ext x
    simp only [mem_filter,mem_sdiff]
    tauto
  have hRowHigh : (A ∩ J) ∩ H = M := by
    ext x
    simp only [M,mem_inter]
    tauto
  have hContacts := card_sdiff_add_card_inter (A ∩ J) H
  rw [hRowLow,hRowHigh,hRow] at hContacts
  change r + M.card = bareContacts G J p at hContacts
  have hOld : 9 ≤ r + M.card + m := by
    have hPart := card_sdiff_add_card_inter A J
    rw [hRow] at hPart
    change (A \ J).card + bareContacts G J p = A.card at hPart
    omega
  have hM3 : M.card ≤ 3 := (card_le_card inter_subset_left).trans_eq hHigh3
  have hExactly (hk : k = 2 * m) : (J \ H).card = r := by
    have hEq : J ∩ U = J \ A := eq_of_subset_of_card_le hNew (by omega)
    apply le_antisymm _ (card_filter_le _ _)
    apply card_le_card
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_sdiff.mp hx
    have hxA : x ∈ A := by
      by_contra h
      have he : x ∈ J \ A := mem_sdiff.mpr ⟨hxJ,h⟩
      rw [← hEq] at he
      exact hxH (mem_filter.mp (mem_inter.mp he).2).1
    exact mem_filter.mpr ⟨hx,(mem_filter.mp hxA).2⟩
  have hSplit := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hSplit
  have hRaw := isolated_raw_deficit (J := J) hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  change B ≤ 5 * J.card + 3 * S.card + δ at hRaw
  have hGrade := noP_eight_isolated_bare_degree_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  have hDiscount := isolated_raw_with_selected_U_discount (I := J) hLow hGrade hIso
  change B + k ≤ 5 * J.card + 4 * S.card at hDiscount
  have hEx := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ hpJ
  simp only [sdiff_empty] at hEx
  change effective G J + (bareContacts G J p - 2) ≤ B at hEx
  have hRanks : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRanks with hn | hn | hn | hn | hn
  · have : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hn
    omega
  · have : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    omega
  · have : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    omega
  · have : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    have he := hExactly (by omega)
    by_cases h4 : 4 ≤ r
    · omega
    have hM : M.card = 3 := by omega
    have hM_q : M ⊆ J.filter (Bare G q) := by
      intro x hx
      obtain ⟨hxAH,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_inter.mp hxAH
      have h : x ∈ H.filter (Bare G p) := mem_filter.mpr ⟨hxH,(mem_filter.mp hxA).2⟩
      rw [hCommon] at h
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp h).2⟩
    have hMq : 3 ≤ bareContacts G J q := by
      have hh := card_le_card hM_q
      change M.card ≤ bareContacts G J q at hh
      omega
    have hqJ : q ∉ J := by
      intro h
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < bareContacts G J q)
      obtain ⟨hxJ,hqx⟩ := mem_filter.mp hx
      exact hJ h hxJ hqx.1.ne hqx.1
    have hTwo := effective_sum_add_two_excess_le_bare_sum hJ hpJ hqJ hpq
    change effective G J + (bareContacts G J p - 2) + (bareContacts G J q - 2) ≤ B at hTwo
    omega
  · have : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ hn
    have he := hExactly (by omega)
    by_cases h3 : 3 ≤ r
    · omega
    have hM : M.card = 3 := by omega
    have hEach (x : Fin 67) (hx : x ∈ M) : 1 ≤ 7 - spokes G H x := by
      obtain ⟨hxAH,_⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_inter.mp hxAH
      have hpx := (mem_filter.mp hxA).2
      have hx8 : spokes G H x ≠ 8 := fun h => hIso x hxH h p hp hpx.1.symm
      have hqRow : x ∈ H.filter (Bare G q) := hCommon ▸ mem_filter.mpr ⟨hxH,hpx⟩
      have hqx := (mem_filter.mp hqRow).2
      have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
        ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
      have hPair : ({p,q} : Finset (Fin 67)) ⊆ H.filter (Bare G x) := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨hp,hRev hpx⟩
        · obtain rfl := mem_singleton.mp hz
          exact mem_filter.mpr ⟨hq,hRev hqx⟩
      have hLe := card_le_card hPair
      rw [card_pair hpq] at hLe
      change 2 ≤ bareContacts G H x at hLe
      have hContact := noP_eight_isolated_X_high_contacts_le hG hNo14 hH hLow hSpokes
        hAlpha hP hCount hIso hxH hx8
      omega
    have hSum := sum_le_sum hEach
    rw [sum_const,smul_eq_mul,mul_one] at hSum
    have hSub : M ⊆ S := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp (mem_inter.mp hx).1).2⟩
    have hLe := sum_le_sum_of_subset_of_nonneg hSub (f := fun x => 7 - spokes G H x)
      (fun _ _ _ => Nat.zero_le _)
    change _ ≤ δ at hLe
    omega

#print axioms noP_eight_isolated_common_hubs_impossible

end Erdos151.Order67.ThirteenHighThirteen
