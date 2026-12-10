import Order67PEmptyEightIsolatedBudget
import Order67ThirteenHighThirteenPSevenSupport

/-! The seven-spoke degree cap in the isolated eight-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent
  omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
private theorem isolated_raw_with_selected_U_discount
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (hGrade : ∀ u, bareDegree G u ≤ 9)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) :
    (∑ x ∈ I, bareDegree G x) + (I ∩ H.filter (fun y => spokes G H y = 8)).card ≤
      5 * I.card + 4 * (I ∩ H).card := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 9 := by
    by_cases hxU : x ∈ U
    · obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
      have hz : bareContacts G H x = 0 := by
        apply card_eq_zero.mpr
        exact eq_empty_iff_forall_notMem.mpr fun y hy =>
          hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
      have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
      simp only [if_pos hxU]
      omega
    · simpa [hxU] using hGrade x
  have hFilt : S.filter (fun x => x ∈ U) = I ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib,← sum_filter,hFilt,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hHigh
  have hL := sum_le_sum (s := I \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ x ∈ I \ (I ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  change (∑ x ∈ I, bareDegree G x) + (I ∩ U).card ≤ 5 * I.card + 4 * S.card
  omega

open Classical in
theorem noP_eight_isolated_seven_spoke_degree_le_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≤ 8 := by
  by_contra! hB
  have hGrade := noP_eight_isolated_bare_degree_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  have hb : bareDegree G u = 9 := by have := hGrade u; omega
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  let C := A \ H
  have hU : U.card = 8 := hCount
  have hA : A.card = 9 := (bare_row_card u).trans hb
  have hAS : (A ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hC : C.card = 7 := by
    have hPart := card_sdiff_add_card_inter A H
    change (A \ H).card = 7
    omega
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements
    (bare_row_independent (G := G) u)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let t := (J ∩ H).card
  have ht := enlargement_chain_high_count (H := H) hChain
  change t + _ ≤ (A ∩ H).card + 2 * m at ht
  have hR : 7 ≤ r + m := by
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPart := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hUnew : J ∩ U ⊆ J \ A := by
    intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    exact mem_sdiff.mpr ⟨hxJ,fun hxA => hIso x hxH hx8 u hu (mem_filter.mp hxA).2.1.symm⟩
  have hkGain : k ≤ (J \ A).card := card_le_card hUnew
  have hk8 : k ≤ 8 := (card_le_card inter_subset_right).trans_eq hU
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hMark := noP_eight_isolated_marked_X_budget hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hIso hJ hu (by omega : spokes G H u ≠ 8) huJ
  change effective G J + r + _ ≤ 5 * J.card + 10 + 3 * k at hMark
  have hRaw := isolated_raw_with_selected_U_discount hLow hGrade hIso (I := J)
  change (∑ x ∈ J, bareDegree G x) + k ≤ 5 * J.card + 4 * t at hRaw
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + t = J.card at hPart
  have hRle : r ≤ (J \ H).card := card_filter_le _ _
  have hTotal : 9 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have hEx := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hEx
  change effective G J + (bareContacts G J u - 2) ≤ _ at hEx
  have hRanks : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRanks with hn | hn | hn | hn | hn
  · have : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hn
    omega
  · have : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    omega
  · have : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    omega
  · have : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    omega
  · have : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ hn
    omega

#print axioms noP_eight_isolated_seven_spoke_degree_le_eight

open Classical in
theorem noP_eight_isolated_maximum_retains_at_most_two
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I) :
    bareContacts G (I \ H) u ≤ 2 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let r := bareContacts G (I \ H) u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hU : U.card = 8 := hCount
  have hk : (I ∩ U).card ≤ 7 := by
    have hs : I ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxI,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huI (h ▸ hxI),hxU⟩
    have hLe := card_le_card hs
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩ : u ∈ U),hU] at hLe
    exact hLe
  by_contra! hR
  change 2 < r at hR
  have hMark := noP_eight_isolated_marked_budget hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hIso hI hu huI
  rw [if_pos hu8] at hMark
  change effective G I + r + δ ≤ 5 * I.card + 10 + 3 * (I ∩ U).card + 2 at hMark
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hI13
  have hZero : δ = 0 := by omega
  have hGrade := noP_eight_isolated_bare_degree_le_nine hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hIso
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 := by
    have hxH := (mem_inter.mp hx).2
    have hDef := single_le_sum (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    change 7 - spokes G H x ≤ δ at hDef
    by_cases hx8 : spokes G H x = 8
    · have hNo : bareContacts G H x = 0 := by
        apply card_eq_zero.mpr
        exact eq_empty_iff_forall_notMem.mpr fun y hy =>
          hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
      have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
      omega
    · have hx7 : spokes G H x = 7 := by have := hSpokes x hxH; omega
      exact noP_eight_isolated_seven_spoke_degree_le_eight hG hNo14 hH hLow
        hSpokes hAlpha hP hCount hIso hxH hx7
  let c : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSpokes⟩
  have hRaw := c.raw_partition_bound I
  change (∑ x ∈ I, bareDegree G x) ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hRaw
  have hHigh := sum_le_sum hEach
  rw [sum_const,smul_eq_mul] at hHigh
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hrLe : r ≤ (I \ H).card := card_filter_le _ _
  have hEx := effective_add_center_excess_le_raw (H := H) hI huI
  change effective G I + (r - 2) ≤ _ at hEx
  omega

#print axioms noP_eight_isolated_maximum_retains_at_most_two

open Classical in
theorem noP_eight_isolated_X_high_contacts_le
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {x : Fin 67} (hx : x ∈ H) (hx8 : spokes G H x ≠ 8) :
    bareContacts G H x ≤ 1 + 2 * (7 - spokes G H x) := by
  have hGrade := noP_eight_isolated_bare_degree_le_nine hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hIso x
  have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
  have hSp := hSpokes x hx
  by_cases hx7 : spokes G H x = 7
  · have := noP_eight_isolated_seven_spoke_degree_le_eight hG hNo14 hH hLow
      hSpokes hAlpha hP hCount hIso hx hx7
    omega
  · omega

#print axioms noP_eight_isolated_X_high_contacts_le

end Erdos151.Order67.ThirteenHighThirteen
