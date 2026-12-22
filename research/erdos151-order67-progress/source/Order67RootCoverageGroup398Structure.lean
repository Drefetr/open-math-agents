import Order67RootCoverageGroup398BProjection
import Order67RootCoverageGroup398Singleton

/-! Geometric grade-cap constraints from a global XII in topology 398. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open scoped BigOperators

private theorem side_row_width (rows : Rows) (S : Finset Vertex)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hTwo : 2 ≤ (outsideSelected S).card) (hU : outsideSelected S ⊆ B)
    (hAll : oldSelected S = univ) (i : Old) : (rows i).card ≤ 3 := by
  by_cases hWeak : (rows i ∩ weakA).Nonempty
  · obtain ⟨k, hk⟩ := hWeak
    exact (card_le_card (weakA_row_subset rows hDegree hRows (mem_inter.mp hk).1 (mem_inter.mp hk).2)).trans
      (by decide +kernel)
  · have hQ : rows i ⊆ B \ outsideSelected S := by
      intro j hj
      have hb := (mem_union.mp (row_sub_unsaturated rows hDegree i hj)).resolve_right
        (fun h => hWeak ⟨j, mem_inter.mpr ⟨hj, h⟩⟩)
      have hi : i ∈ oldSelected S := by rw [hAll]; exact mem_univ _
      exact mem_sdiff.mpr ⟨hb, fun hjU => unattached_in_chosen_old hInd hi hjU hj⟩
    have hCard := B_part_card hU
    exact (card_le_card hQ).trans (by omega)

private theorem omitted_old_residual_capacity (rows : Rows) (O : Finset Old) (Q : Finset Outside)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5) (hQ : Q ⊆ regular)
    {i : Old} (hi : i ∉ O) :
    (∑ j ∈ Q, attachments rows O j) + (rows i ∩ Q).card ≤ 2 * Q.card := by
  have hCount : (rows i ∩ Q).card = ∑ j ∈ Q, (if j ∈ rows i then 1 else 0) := by
    rw [← sum_filter]
    have heq : Q.filter (fun j => j ∈ rows i) = rows i ∩ Q := by ext j; simp [and_comm]
    simp [heq]
  rw [hCount, ← sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ Q, (2 : Nat) := by
      apply sum_le_sum
      intro j hj
      let F := O.filter (fun k => j ∈ rows k)
      have hCap := attachment_le rows hDegree univ j
      have hFixed : ∀ j ∈ regular, outsideCap j = 2 := by decide +kernel
      rw [hFixed j (hQ hj)] at hCap
      by_cases hMem : j ∈ rows i
      · have hSub : insert i F ⊆ univ.filter (fun k : Old => j ∈ rows k) := by
          intro k hk
          exact mem_filter.mpr ⟨mem_univ _, (mem_insert.mp hk).elim
            (fun heq => heq.symm ▸ hMem) (fun h => (mem_filter.mp h).2)⟩
        have hN : i ∉ F := fun h => hi (mem_filter.mp h).1
        have hCard := card_le_card hSub
        rw [card_insert_of_notMem hN] at hCard
        change attachments rows O j + 1 ≤ attachments rows univ j at hCard
        rw [if_pos hMem]
        omega
      · have hle := attachment_le rows hDegree O j
        rw [hFixed j (hQ hj)] at hle
        simpa [hMem] using hle
    _ = _ := by simp [Nat.mul_comm]

private theorem missing_old_width (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k)
    (hRoot : rootVertex ∉ S) (hU : outsideSelected S ⊆ B)
    (hSpecial : (0 : Outside) ∈ outsideSelected S) (hBudget : globalPrice rows S d ≤ 4)
    (hCases :
      let O := oldSelected S
      let U := outsideSelected S
      let D := oldDef O d
      let L := ∑ j ∈ B \ U, attachments rows O j
      (U.card = 3 ∧ D ≤ 1 ∧ 3 + D ≤ L) ∨ (U.card = 4 ∧ D = 0 ∧ 2 ≤ L)) :
    ∀ i : Old, (rows i).card ≤ 3 := by
  let O := oldSelected S
  let U := outsideSelected S
  let Q := B \ U
  let D := oldDef O d
  let T := (U.erase 0).filter fun j => 0 < attachments rows univ j
  let L := ∑ j ∈ Q, attachments rows O j
  have hQCard : Q.card + U.card = 5 := B_part_card hU
  have hQ : Q ⊆ regular := fun j hj =>
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp hj).2 (h.symm ▸ hSpecial), (mem_sdiff.mp hj).1⟩
  have hLower := global_price_lower rows S d hRoot
  have hPrice := selected_B_price rows U d hU hD
  rw [if_pos hSpecial, if_pos hSpecial] at hPrice
  change U.card - 1 + T.card + min 2 (attachments rows univ 0 - 1) ≤ outsideDef U d at hPrice
  change D + outsideDef U d + outsideShort rows O U + oldShort rows O U ≤ _ at hLower
  change (U.card = 3 ∧ D ≤ 1 ∧ 3 + D ≤ L) ∨ (U.card = 4 ∧ D = 0 ∧ 2 ≤ L) at hCases
  intro i
  by_cases hi : i ∈ O
  · have hSmall : D ≤ 1 := by rcases hCases with h | h <;> omega
    obtain ⟨hd, hle⟩ := old_defs_point rows O d hD i hi
    change d (oldVertex i) ≤ D at hle
    unfold spokeDeficit at hd
    split at hd <;> (try split at hd) <;> omega
  · by_cases hWeak : (rows i ∩ weakA).Nonempty
    · obtain ⟨k, hk⟩ := hWeak
      exact (card_le_card (weakA_row_subset rows hDegree hRows (mem_inter.mp hk).1 (mem_inter.mp hk).2)).trans
        (by decide +kernel)
    · have hB : rows i ⊆ B := fun j hj =>
        (mem_union.mp (row_sub_unsaturated rows hDegree i hj)).resolve_right
          (fun h => hWeak ⟨j, mem_inter.mpr ⟨hj, h⟩⟩)
      let X := rows i ∩ U
      let Y := rows i ∩ Q
      have hSplit : (rows i).card = Y.card + X.card := by
        have hI : rows i ∩ U = X := rfl
        have hY : rows i \ U = Y := by
          ext j
          exact ⟨fun h => mem_inter.mpr ⟨(mem_sdiff.mp h).1, mem_sdiff.mpr
            ⟨hB (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩⟩,
            fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).1, (mem_sdiff.mp (mem_inter.mp h).2).2⟩⟩
        have hh := card_sdiff_add_card_inter (rows i) U
        rwa [hY, hI, eq_comm] at hh
      have hQbound : L + Y.card ≤ 2 * Q.card :=
        omitted_old_residual_capacity rows O Q hDegree hQ hi
      have hXsub : X ⊆ U := inter_subset_right
      have hXmax : X.card ≤ U.card := card_le_card hXsub
      rcases hCases with ⟨hThree, hd, hL⟩ | ⟨hFour, hd, hL⟩
      · by_contra! hLarge
        have hUeq : X = U := eq_of_subset_of_card_le hXsub (by omega)
        have hT : T = U.erase 0 := by
          apply filter_eq_self.mpr
          intro j hj
          have hjX : j ∈ X := hUeq.symm ▸ mem_of_mem_erase hj
          exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hjX).1⟩⟩
        have hTtwo : T.card = 2 := by rw [hT, card_erase_of_mem hSpecial, hThree]
        have hZero : outsideShort rows O U = 0 := by omega
        have hFourL : 4 ≤ L := by
          change 4 ≤ ∑ j ∈ Q, attachments rows O j
          have hQTwo : Q.card = 2 := by omega
          calc
            _ = ∑ _ ∈ Q, (2 : Nat) := by simp [hQTwo]
            _ ≤ _ := by
              refine sum_le_sum fun j hj => ?_
              obtain ⟨hb, hn⟩ := mem_sdiff.mp hj
              have hl := single_le_sum (f := fun k => 2 - (outsideCross U k + attachments rows O k))
                (fun _ _ => Nat.zero_le _) (a := j) (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
              change 2 - (outsideCross U j + attachments rows O j) ≤ outsideShort rows O U at hl
              rw [cross_B_same hU hb] at hl
              omega
        omega
      · have hTone : T.card ≤ 1 := by omega
        have hSub : X.erase 0 ⊆ T := by
          intro j hj
          obtain ⟨h0, hX⟩ := mem_erase.mp hj
          obtain ⟨hR, hJU⟩ := mem_inter.mp hX
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨h0, hJU⟩,
            card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hR⟩⟩⟩
        have hXSmall : X.card ≤ 2 := by
          have hBound := card_le_card hSub
          by_cases h0 : (0 : Outside) ∈ X
          · rw [card_erase_of_mem h0] at hBound
            omega
          · rw [erase_eq_of_notMem h0] at hBound
            omega
        omega

private theorem hot_columns_omitted {rows : Rows} {S : Finset Vertex}
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w) (hOld : 4 ≤ (oldSelected S).card) :
    gradeTenColumns rows B ⊆ B \ outsideSelected S := by
  intro j hj
  obtain ⟨hjB, hjD⟩ := mem_filter.mp hj
  refine mem_sdiff.mpr ⟨hjB, fun hjU => ?_⟩
  have hAtt := selected_attachment_bound hInd hjU
  have hd : outsideDegree j ≤ 3 := by
    rw [outsideDegree_eq]
    by_cases h0 : j = 0 <;> simp [h0, hjB]
  rw [degree_outside] at hjD
  omega

theorem all_old_width_budget (rows : Rows) (Q : Finset Outside) (d : Vertex → Nat)
    (hQ : Q ⊆ B) (hRows : ∀ i : Old, (rows i).card ≤ 3)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v) :
    (∑ j ∈ Q, attachments rows univ j) + (∑ j ∈ weakA, attachments rows univ j) ≤ 5 + oldDef univ d := by
  rw [Q_weak_attachments rows univ Q hQ]
  calc
    _ ≤ ∑ i : Old, (1 + d (oldVertex i)) := by
      apply sum_le_sum
      intro i _
      have hCard : (rows i ∩ (Q ∪ weakA)).card ≤ (rows i).card := card_le_card inter_subset_left
      have hMax := hRows i
      have hd := (old_defs_point rows univ d hD i (mem_univ _)).1
      unfold spokeDeficit at hd
      split at hd <;> (try split at hd) <;> omega
    _ = _ := by simp [oldDef, sum_add_distrib]

theorem chosen_old_outside_short (rows : Rows) (O : Finset Old) (U : Finset Outside) (hU : U ⊆ B) :
    (∑ j ∈ B \ U, (2 - attachments rows O j)) ≤ outsideShort rows O U := by
  unfold outsideShort
  calc
    _ = ∑ j ∈ B \ U, (2 - (outsideCross U j + attachments rows O j)) := by
      apply sum_congr rfl
      intro j hj
      rw [cross_B_same hU (mem_sdiff.mp hj).1, Nat.zero_add]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2⟩) (fun _ _ _ => Nat.zero_le _)

theorem special_hot_bounds (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hRoot : rootVertex ∉ S) (hU : outsideSelected S ⊆ B) (hAll : oldSelected S = univ)
    (hRows : ∀ i : Old, (rows i).card ≤ 3) (hBudget : globalPrice rows S d ≤ 4)
    (hHot : 5 ≤ (neighbors outside rows (outsideVertex 0)).card) :
    3 ≤ (outsideSelected S).card ∧
      (∑ j ∈ weakA, attachments rows univ j) ≤ (outsideSelected S).card - 3 := by
  let U := outsideSelected S
  let Q := B \ U
  let a := ∑ j ∈ weakA, attachments rows univ j
  let D := oldDef univ d
  let L := ∑ j ∈ Q, attachments rows univ j
  let sh := ∑ j ∈ Q, (2 - attachments rows univ j)
  have hAtt : attachments rows univ 0 = 4 := by
    have hh := hDegree (outsideVertex 0)
    rw [degree_outside, show outsideDegree 0 = 1 by decide +kernel] at hh hHot
    omega
  have hZero : (0 : Outside) ∉ U := by
    intro hu
    have hh := selected_attachment_bound hInd hu
    rw [hAll, card_univ, Fintype.card_fin, hAtt] at hh
    omega
  have hReg : U ⊆ regular := by
    intro j hj
    refine mem_erase.mpr ⟨?_, hU hj⟩
    rintro rfl
    exact hZero hj
  have hU4 : U.card ≤ 4 := (card_le_card hReg).trans regular_card.le
  have hQCard : Q.card + U.card = 5 := B_part_card hU
  have hQ0 : (0 : Outside) ∈ Q := mem_sdiff.mpr ⟨by decide, hZero⟩
  have hCapacity : 2 * (5 - U.card) + 2 ≤ L + sh := by
    have hBoth : 2 * Q.card + 2 ≤ L + sh := by
      change 2 * Q.card + 2 ≤ (∑ j ∈ Q, attachments rows univ j) + ∑ j ∈ Q, (2 - attachments rows univ j)
      rw [← sum_add_distrib]
      calc
        _ = ∑ j ∈ Q, (2 + if j = (0 : Outside) then 2 else 0) := by
          simp [sum_add_distrib, hQ0, Nat.mul_comm]
        _ ≤ _ := by
          refine sum_le_sum fun j _ => ?_
          by_cases h : j = 0
          · subst j
            simp [hAtt]
          · rw [if_neg h]
            omega
    omega
  have hOld : L + a ≤ 5 + D := all_old_width_budget rows Q d sdiff_subset hRows hD
  have hDef := selected_B_price rows U d hU hD
  rw [if_neg hZero, if_neg hZero] at hDef
  have hShort : sh ≤ outsideShort rows univ U := chosen_old_outside_short rows univ U hU
  have hPrice := global_price_lower rows S d hRoot
  rw [hAll] at hPrice
  change D + outsideDef U d + outsideShort rows univ U + oldShort rows univ U ≤ _ at hPrice
  have hBudget' : D + U.card + sh ≤ 4 := by omega
  exact saturated_zero_bound U.card D sh L a hU4 hOld hBudget' hCapacity

/-- The full geometric hypotheses of the singleton rank projection follow
from the actual high geometry and the established optimistic global budget. -/
theorem optimistic_geometry {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses outside rows selected rank) : SingletonGeometry rows := by
  let S := selected false
  let U := outsideSelected S
  let O := oldSelected S
  let d := fun v => spokeDeficit (neighbors outside rows v).card
  have hPrice : globalPrice rows S d ≤ 4 := by
    simpa [globalPrice, RootCoverageCircuit.global_cost] using h.globalCost
  have hDef : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v := fun _ => le_rfl
  have hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w := h.independent false
  obtain ⟨hRoot, hCase⟩ := global_mixed_or_B rows S d h.degree hDef hInd h.globalLower hPrice
  have hHotU (hOld : 4 ≤ O.card) : gradeTenColumns rows B ⊆ B \ U :=
    hot_columns_omitted hInd hOld
  rcases hCase with hU | ⟨h0, hAll, _, hWidth⟩
  · obtain ⟨hTwo, hCase⟩ :=
      B_support_layout rows S d h.degree hDef h.independentRows hInd hRoot hU h.globalLower hPrice
    change 2 ≤ U.card at hTwo
    have hQCard : (B \ U).card + U.card = 5 := B_part_card hU
    rcases hCase with hAll | ⟨hFour, h0, hRest⟩
    · change O = univ at hAll
      have hFive : O.card = 5 := by rw [hAll, card_univ, Fintype.card_fin]
      have hRows := side_row_width rows S h.degree h.independentRows hInd hTwo hU hAll
      have hSub := hHotU (by omega)
      refine ⟨hRows, (card_le_card hSub).trans (by omega), fun h0 => ?_⟩
      have hSmall := special_hot_bounds rows S d h.degree hDef hInd hRoot hU hAll hRows hPrice h0
      change 3 ≤ U.card ∧ (∑ j ∈ weakA, attachments rows univ j) ≤ U.card - 3 at hSmall
      have hFour : U.card ≤ 4 := by
        by_contra! hn
        have hEq : U = B := eq_of_subset_of_card_le hU (by rw [B_card]; omega)
        have hMem : (0 : Outside) ∈ U := by rw [hEq]; decide
        have hAtt := selected_attachment_bound hInd hMem
        change attachments rows univ 0 ≤ 5 - O.card at hAtt
        rw [hAll, card_univ, Fintype.card_fin] at hAtt
        rw [degree_outside, show outsideDegree 0 = 1 by decide +kernel] at h0
        omega
      refine ⟨(card_le_card hSub).trans (by omega), ?_⟩
      by_contra! hw
      have h5 := hw.1
      have h6 := hw.2
      rw [degree_outside, show outsideDegree 5 = 4 by decide +kernel] at h5
      rw [degree_outside, show outsideDegree 6 = 4 by decide +kernel] at h6
      rw [weakA, sum_insert (by decide : (5 : Outside) ∉ ({6} : Finset Outside)), sum_singleton] at hSmall
      omega
    · change O.card = 4 at hFour
      have hRows := missing_old_width rows S d h.degree hDef h.independentRows hRoot hU h0 hPrice hRest
      have hSub := hHotU hFour.ge
      refine ⟨hRows, (card_le_card hSub).trans (by omega), fun h0Hot => ?_⟩
      have hAtt := selected_attachment_bound hInd h0
      change attachments rows univ 0 ≤ 5 - O.card at hAtt
      rw [degree_outside, show outsideDegree 0 = 1 by decide +kernel] at h0Hot
      omega
  · change O = univ at hAll
    have hTot : (∑ j ∈ B, attachments rows univ j) ≤ 5 := by
      rw [← attachment_cut]
      simpa using (sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (hWidth i).le :
        (∑ i : Old, (rows i ∩ B).card) ≤ ∑ _ : Old, 1)
    have hHot : 2 * (gradeTenColumns rows B).card ≤ ∑ j ∈ B, attachments rows univ j := by
      calc
        _ = ∑ _ ∈ gradeTenColumns rows B, (2 : Nat) := by simp [Nat.mul_comm]
        _ ≤ ∑ j ∈ gradeTenColumns rows B, attachments rows univ j := by
          apply sum_le_sum
          intro j hj
          obtain ⟨hb, hdeg⟩ := mem_filter.mp hj
          rw [degree_outside] at hdeg
          rw [outsideDegree_eq, if_pos hb] at hdeg
          split at hdeg <;> omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    refine ⟨fun i => (hWidth i).le.trans (by decide), by omega, fun h0Hot => ?_⟩
    have hAtt := selected_attachment_bound hInd h0
    change attachments rows univ 0 ≤ 5 - O.card at hAtt
    rw [hAll, card_univ, Fintype.card_fin] at hAtt
    rw [degree_outside, show outsideDegree 0 = 1 by decide +kernel] at h0Hot
    omega

end Erdos151.Order67.RootCoverageGroup398
