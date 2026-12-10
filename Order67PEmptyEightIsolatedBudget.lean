import Order67PEmptyLargeAProfiles

/-! Effective budgets when the eight-spoke class is isolated among highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent)

open Classical in
theorem noP_eight_isolated_effective_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hH : H.card = 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) :
    effective G I ≤ 5 * I.card + 10 +
      3 * (I ∩ H.filter (fun y => spokes G H y = 8)).card := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let S := I ∩ H
  let k := (I ∩ U).card
  let s := (I ∩ X).card
  have hU : U.card = 8 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hX : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset hUH,hH,hU]
  have hs : s ≤ 5 := (card_le_card inter_subset_right).trans_eq hX
  have hCap := noP_isolated_eight_spoke_effective_cap hH hSpokes hLow hI
    (fun u hu hu8 v hv _ => hIso u hu hu8 v hv)
  change effective G I ≤ 5 * I.card + 3 * S.card + (X.card - s) * min 2 s - s at hCap
  change effective G I ≤ 5 * I.card + 10 + 3 * k
  have hPart := card_sdiff_add_card_inter S U
  have hT : S \ U = I ∩ X := by
    ext y
    simp only [S,X,mem_inter,mem_sdiff]
    tauto
  have hInt : S ∩ U = I ∩ U := by
    ext y
    simp only [S,U,mem_inter,mem_filter]
    tauto
  rw [hT,hInt] at hPart
  change s + k = S.card at hPart
  rw [hX] at hCap
  have hNum : 3 * s + (5 - s) * min 2 s ≤ 10 + s := by
    interval_cases s <;> decide
  omega

#print axioms noP_eight_isolated_effective_budget

open Classical in
theorem noP_isolated_marked_budget_by_count
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    let U := H.filter fun y => spokes G H y = 8
    effective G I + bareContacts G (I \ H) u + (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤
      5 * I.card + 2 * (13 - U.card) + 3 * (I ∩ U).card +
        (if spokes G H u = 8 then 2 else 0) := by
  let U := H.filter fun y => spokes G H y = 8
  let V := (U \ I).erase u
  let W := (H \ I).erase u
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
  have hLe := sum_le_sum_of_subset_of_nonneg hV (f := q) (fun _ _ _ => Nat.zero_le _)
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
  have hMain := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes
    hAlpha hP hI hu huI (le_refl (effective G I))
  change effective G I + U.card + bareContacts G (I \ H) u +
    (∑ x ∈ I ∩ H, (7 - spokes G H x)) + _ + (∑ y ∈ W, q y) ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hMain
  change _ ≤ 5 * I.card + 2 * (13 - U.card) + 3 * (I ∩ U).card +
    (if spokes G H u = 8 then 2 else 0)
  by_cases hu8 : spokes G H u = 8
  · simp only [if_pos hu8] at hVcard hMain ⊢
    omega
  · simp only [if_neg hu8] at hVcard hMain ⊢
    omega

#print axioms noP_isolated_marked_budget_by_count

open Classical in
theorem noP_eight_isolated_marked_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    effective G I + bareContacts G (I \ H) u + (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤
      5 * I.card + 10 + 3 * (I ∩ H.filter (fun y => spokes G H y = 8)).card +
        (if spokes G H u = 8 then 2 else 0) := by
  have h := noP_isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP hIso hI hu huI
  simp only [hCount] at h
  exact h

#print axioms noP_eight_isolated_marked_budget

open Classical in
theorem noP_eight_isolated_marked_X_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u ≠ 8) (huI : u ∉ I) :
    effective G I + bareContacts G (I \ H) u + (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤
      5 * I.card + 10 + 3 * (I ∩ H.filter (fun y => spokes G H y = 8)).card := by
  simpa only [if_neg hu8,add_zero] using
    noP_eight_isolated_marked_budget hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hI hu huI

#print axioms noP_eight_isolated_marked_X_budget

open Classical in
theorem noP_eight_isolated_bare_degree_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) :
    ∀ u, bareDegree G u ≤ 9 := by
  intro u
  by_cases hu : u ∈ H
  · by_cases hu8 : spokes G H u = 8
    · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hu hu8
    · by_contra! hB
      let U := H.filter fun y => spokes G H y = 8
      let A := bareRow G u
      have hA10 : 10 ≤ A.card := by
        change 10 ≤ (bareRow G u).card
        rw [bare_row_card]
        omega
      obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements
        (bare_row_independent (G := G) u)
      change EnlargementChain A J m at hChain
      obtain ⟨hSize,_,hGain⟩ := enlargement_chain_bounds hChain
      have hTop := hJ.card_le_indepNum.trans_eq hAlpha
      have hSub : J ∩ U ⊆ J \ A := by
        intro x hx
        obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
        obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
        exact mem_sdiff.mpr ⟨hxJ,fun hxA => hIso x hxH hx8 u hu (mem_filter.mp hxA).2.1.symm⟩
      have hK := card_le_card hSub
      have hEff := noP_eight_isolated_effective_budget hH hLow hSpokes hCount hIso hJ
      change effective G J ≤ 5 * J.card + 10 + 3 * (J ∩ U).card at hEff
      have hRanks : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
      rcases hRanks with hn | hn | hn | hn
      · have : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
        omega
      · have : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
        omega
      · have : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
        omega
      · have : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ hn
        omega
  · exact (hLow u hu).trans (by decide)

#print axioms noP_eight_isolated_bare_degree_le_nine

end Erdos151.Order67.ThirteenHighThirteen
