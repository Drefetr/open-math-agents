import Order67ThirteenHighTwelveNoPMarked

/-! The marked budget for ordinarily isolated eight-spoke highs at rank twelve. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_isolated_marked_budget_with_shortages
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    let U := H.filter fun y => spokes G H y = 8
    effective G I + bareContacts G (I \ H) u + (∑ x ∈ I ∩ H, (7 - spokes G H x)) +
      (∑ y ∈ ((H \ U) \ I).erase u, (2 - bareContacts G (I ∩ H) y)) ≤
      5 * I.card + 2 * (13 - U.card) + 3 * (I ∩ U).card +
        (if spokes G H u = 8 then 2 else 0) := by
  let U := H.filter fun y => spokes G H y = 8
  let V := (U \ I).erase u
  let W := (H \ I).erase u
  let Y := ((H \ U) \ I).erase u
  let S := I ∩ H
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hU : U.card ≤ 13 := (card_le_card (show U ⊆ H from filter_subset _ _)).trans_eq hH
  have hV : V ⊆ W := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨hyU,hyI⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hy8⟩ := mem_filter.mp hyU
    exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hyH,hyI⟩⟩
  have hEach (y : Fin 67) (hy : y ∈ V) : q y = 1 := by
    have hyU := (mem_sdiff.mp (mem_erase.mp hy).2).1
    obtain ⟨hyH,hy8⟩ := mem_filter.mp hyU
    have hz : bareContacts G S y = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr (fun z hz =>
        hIso y hyH hy8 z (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2.1)
    simp [q,hyU,hz]
  have hSum : (∑ y ∈ V, q y) = V.card := by
    rw [sum_congr rfl hEach,sum_const,smul_eq_mul,mul_one]
  have hY : Y ⊆ W := by
    intro y hy
    obtain ⟨hyn,hy⟩ := mem_erase.mp hy
    obtain ⟨hyX,hyI⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨hyn,mem_sdiff.mpr ⟨(mem_sdiff.mp hyX).1,hyI⟩⟩
  have hYU (y : Fin 67) (hy : y ∈ Y) : y ∉ U :=
    (mem_sdiff.mp (mem_sdiff.mp (mem_erase.mp hy).2).1).2
  have hDisj : Disjoint V Y := Finset.disjoint_left.mpr (fun y hv hy =>
    hYU y hy (mem_sdiff.mp (mem_erase.mp hv).2).1)
  have hLe := sum_le_sum_of_subset_of_nonneg (union_subset hV hY) (f := q) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hDisj,hSum] at hLe
  have hYsum : (∑ y ∈ Y, q y) = ∑ y ∈ Y, (2 - bareContacts G S y) := by
    apply sum_congr rfl
    intro y hy
    simp only [q,if_neg (hYU y hy),Nat.sub_zero]
  rw [hYsum] at hLe
  change V.card + (∑ y ∈ Y, (2 - bareContacts G S y)) ≤ ∑ y ∈ W, q y at hLe
  have hPart := card_sdiff_add_card_inter U I
  rw [inter_comm U I] at hPart
  have hVcard : V.card + (I ∩ U).card +
      (if spokes G H u = 8 then 1 else 0) = U.card := by
    change ((U \ I).erase u).card + (I ∩ U).card +
      (if spokes G H u = 8 then 1 else 0) = U.card
    by_cases hu8 : spokes G H u = 8
    · have huV : u ∈ U \ I := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,hu8⟩,huI⟩
      rw [card_erase_of_mem huV,if_pos hu8]
      have := card_pos.mpr ⟨u,huV⟩
      omega
    · have huV : u ∉ U \ I := fun h => hu8 (mem_filter.mp (mem_sdiff.mp h).1).2
      rw [erase_eq_of_notMem huV,if_neg hu8]
      omega
  have hMain := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hI hu huI (le_refl (effective G I))
  change effective G I + U.card + bareContacts G (I \ H) u +
    (∑ x ∈ S, (7 - spokes G H x)) + _ + (∑ y ∈ W, q y) ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hMain
  change effective G I + bareContacts G (I \ H) u + (∑ x ∈ S, (7 - spokes G H x)) +
    (∑ y ∈ Y, (2 - bareContacts G S y)) ≤ 5 * I.card + 2 * (13 - U.card) + 3 * (I ∩ U).card +
    (if spokes G H u = 8 then 2 else 0)
  by_cases hu8 : spokes G H u = 8
  · simp only [if_pos hu8] at hVcard hMain ⊢
    omega
  · simp only [if_neg hu8] at hVcard hMain ⊢
    omega

#print axioms rank_twelve_no_p_isolated_marked_budget_with_shortages

open Classical in
theorem rank_twelve_no_p_isolated_marked_budget_by_count
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    let U := H.filter fun y => spokes G H y = 8
    effective G I + bareContacts G (I \ H) u + (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤
      5 * I.card + 2 * (13 - U.card) + 3 * (I ∩ U).card + (if spokes G H u = 8 then 2 else 0) := by
  have h := rank_twelve_no_p_isolated_marked_budget_with_shortages ctx hH hAlpha hP hIso hI hu huI
  exact le_trans (Nat.le_add_right _ _) h

#print axioms rank_twelve_no_p_isolated_marked_budget_by_count
end Erdos151.Order67
