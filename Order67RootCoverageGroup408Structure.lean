import Order67RootCoverageGroup408Packing

/-! Structural constraints on the outside and old high columns before the
local grade cuts at topology 408. -/
namespace Erdos151.Order67.RootCoverageGroup408

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open scoped BigOperators

private theorem mixed_short_exact (rows : Rows) (O : Finset Old) (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5) :
    outsideShort rows O {0, 5} = 2 + ∑ j ∈ regular, (1 - attachments rows O j) := by
  have hPartition : univ \ ({0, 5} : Finset Outside) = saturated ∪ regular := by decide +kernel
  have hDisj : Disjoint saturated regular := by decide +kernel
  unfold outsideShort
  rw [hPartition, sum_union hDisj]
  have hSat : (∑ j ∈ saturated, (2 - (outsideCross {0, 5} j + attachments rows O j))) = 2 := by
    calc
      _ = ∑ j ∈ saturated, (1 : Nat) := by
        apply sum_congr rfl
        intro j hj
        have ht : ∀ j ∈ saturated, outsideCross {0, 5} j = 1 ∧ outsideCap j = 0 := by decide +kernel
        have hc := attachment_le rows hDegree O j
        rw [(ht j hj).2] at hc
        rw [(ht j hj).1, Nat.eq_zero_of_le_zero hc]
      _ = _ := by rw [sum_const, smul_eq_mul, saturated_card, Nat.mul_one]
  rw [hSat]
  congr 1
  apply sum_congr rfl
  intro j hj
  have ht : ∀ j ∈ regular, outsideCross {0, 5} j = 1 := by decide +kernel
  rw [ht j hj]
  omega

theorem mixed_layout (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRoot : rootVertex ∉ S) (hPair : outsideSelected S = {0, 5})
    (hBudget : globalPrice rows S d ≤ 4) :
    oldSelected S = univ ∧ oldDef (oldSelected S) d = 0 ∧
      attachments rows univ 0 = 0 ∧
      ∀ j ∈ regular, 1 ≤ attachments rows (oldSelected S) j := by
  let O := oldSelected S
  let U := outsideSelected S
  have hDef0 : (if 0 < attachments rows univ 0 then (1 : Nat) else 0) ≤ d (outsideVertex 0) := by
    have h := hD (outsideVertex 0)
    rw [degree_outside, show outsideDegree 0 = 2 by decide +kernel] at h
    unfold spokeDeficit at h
    split at h <;> (try split at h) <;> split <;> omega
  have hDef5 : 2 ≤ d (outsideVertex 5) := by
    have h := hD (outsideVertex 5)
    rw [degree_outside, show outsideDegree 5 = 4 by decide +kernel, spokeDeficit,
      if_neg (by omega), if_neg (by omega)] at h
    exact h
  have hOutside : outsideDef U d = d (outsideVertex 0) + d (outsideVertex 5) := by
    unfold U outsideDef
    rw [hPair, sum_insert (by decide : (0 : Outside) ∉ ({5} : Finset Outside)), sum_singleton]
  have hLower := global_price_lower rows S d hRoot
  change oldDef O d + outsideDef U d + outsideShort rows O U + oldShort rows O U ≤ _ at hLower
  have hShort : outsideShort rows O U = 2 + ∑ j ∈ regular, (1 - attachments rows O j) := by
    change outsideShort rows O (outsideSelected S) = _
    rw [hPair]
    exact mixed_short_exact rows O hDegree
  rw [hOutside, hShort] at hLower
  have hZero : attachments rows univ 0 = 0 := by
    by_contra! hz
    rw [if_pos (by omega)] at hDef0
    omega
  have hOldShort : oldShort rows O U = 0 := by omega
  have hO : O = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hi
    have hNoZero : (0 : Outside) ∉ rows i := by
      intro hz
      have hPos : 0 < attachments rows univ 0 := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
      omega
    have hWidth : (rows i ∩ U).card ≤ 1 := by
      have hSub : rows i ∩ U ⊆ ({5} : Finset Outside) := by
        intro j hj
        obtain ⟨hr, hu⟩ := mem_inter.mp hj
        change j ∈ outsideSelected S at hu
        rw [hPair] at hu
        simp only [mem_insert, mem_singleton] at hu ⊢
        rcases hu with rfl | rfl
        · exact False.elim (hNoZero hr)
        · rfl
      simpa using card_le_card hSub
    have hOne := single_le_sum (f := fun k => 2 - (rows k ∩ U).card)
      (fun _ _ => Nat.zero_le _) (a := i) (mem_sdiff.mpr ⟨mem_univ _, hi⟩)
    change 2 - (rows i ∩ U).card ≤ oldShort rows O U at hOne
    omega
  refine ⟨hO, by change oldDef O d = 0; omega, hZero, ?_⟩
  intro j hj
  have hOne := single_le_sum (f := fun k => 1 - attachments rows O k)
    (fun _ _ => Nat.zero_le _) hj
  change 1 ≤ attachments rows O j
  omega

theorem omitted_regular_saturates (rows : Rows) (O : Finset Old) (U : Finset Outside)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hU : U ⊆ B) (hThree : U.card = 3) (hSpecial : (0 : Outside) ∈ U)
    (hCut : 4 ≤ ∑ j ∈ B \ U, attachments rows O j) {j : Outside} (hj : j ∈ B \ U) :
    attachments rows O j = 2 := by
  let Q := B \ U
  have hSize : Q.card = 2 := by
    have hPart : Q.card + U.card = 5 := B_part_card hU
    omega
  have hCap (k : Outside) (hk : k ∈ Q) : attachments rows O k ≤ 2 := by
    obtain ⟨hkB, hkU⟩ := mem_sdiff.mp hk
    have hk0 : k ≠ 0 := fun h => hkU (h.symm ▸ hSpecial)
    have h := attachment_le rows hDegree O k
    simpa only [outsideCap, outsideDegree_eq, if_neg hk0, if_pos hkB, Nat.reduceSub] using h
  have hRest : (∑ k ∈ Q.erase j, attachments rows O k) ≤ 2 := by
    calc
      _ ≤ ∑ _ ∈ Q.erase j, (2 : Nat) := sum_le_sum fun k hk => hCap k (mem_of_mem_erase hk)
      _ = _ := by rw [sum_const, smul_eq_mul, card_erase_of_mem hj, hSize]
  have hSplit := sum_erase_add Q (attachments rows O) hj
  change 4 ≤ ∑ k ∈ Q, attachments rows O k at hCut
  have hAt := hCap j hj
  omega

theorem omitted_old_no_regular (rows : Rows) (O : Finset Old) (U : Finset Outside)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hU : U ⊆ B) (hThree : U.card = 3) (hSpecial : (0 : Outside) ∈ U)
    (hCut : 4 ≤ ∑ j ∈ B \ U, attachments rows O j) {i : Old} (hi : i ∉ O)
    {j : Outside} (hj : j ∈ B \ U) : j ∉ rows i := by
  intro hr
  obtain ⟨hjB, hjU⟩ := mem_sdiff.mp hj
  have hj0 : j ≠ 0 := fun h => hjU (h.symm ▸ hSpecial)
  have hFull := omitted_regular_saturates rows O U hDegree hU hThree hSpecial hCut hj
  have hCap := attachment_le rows hDegree univ j
  simp only [outsideCap, outsideDegree_eq, if_neg hj0, if_pos hjB, Nat.reduceSub] at hCap
  have hSub : insert i (O.filter fun k => j ∈ rows k) ⊆ univ.filter (fun k => j ∈ rows k) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, (mem_insert.mp hk).elim (fun h => h.symm ▸ hr) (fun h => (mem_filter.mp h).2)⟩
  have hCard := card_le_card hSub
  have hNot : i ∉ O.filter (fun k => j ∈ rows k) := fun h => hi (mem_filter.mp h).1
  rw [card_insert_of_notMem hNot] at hCard
  change attachments rows O j + 1 ≤ attachments rows univ j at hCard
  omega

theorem chosen_column_attachment_bound {rows : Rows} {S : Finset Vertex}
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    {j : Outside} (hj : j ∈ outsideSelected S) :
    attachments rows univ j ≤ 5 - (oldSelected S).card := by
  rw [← old_part_card]
  apply card_le_card
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
    unattached_in_chosen_old hInd h hj (mem_filter.mp hi).2⟩

theorem outsideDegree_B_le_three {j : Outside} (hj : j ∈ B) : outsideDegree j ≤ 3 := by
  rw [outsideDegree_eq]
  by_cases h : j = 0 <;> simp [h, hj]

def hotColumns (rows : Rows) : Finset Outside :=
  B.filter fun j => 5 ≤ (neighbors outside rows (outsideVertex j)).card

/-- Before any local cuts, the major outside side has at most three columns
capable of carrying grade ten, and every old row has at most three attachments. -/
theorem optimistic_geometry {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses outside rows selected rank) :
    (∀ i : Old, (rows i).card ≤ 3) ∧ (hotColumns rows).card ≤ 3 := by
  let S := selected false
  let U := outsideSelected S
  let O := oldSelected S
  let d := fun v => spokeDeficit (neighbors outside rows v).card
  have hPrice : globalPrice rows S d ≤ 4 := by
    simpa [globalPrice, RootCoverageCircuit.global_cost] using h.globalCost
  have hDef : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v := fun _ => le_rfl
  have hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w := h.independent false
  obtain ⟨hRoot, hCase⟩ := global_root_omitted rows S d h.degree hDef hInd h.globalLower hPrice
  rcases hCase with hU | hPair
  · obtain ⟨hTwo, hLayout⟩ :=
      B_support_layout rows S d h.degree hDef h.independentRows hRoot hU h.globalLower hPrice
    change 2 ≤ U.card at hTwo
    let Q := B \ U
    have hSize : Q.card + U.card = 5 := B_part_card hU
    have hHotBound (hOld : 4 ≤ O.card) : (hotColumns rows).card ≤ 3 := by
      have hSub : hotColumns rows ⊆ Q := by
        intro j hj
        obtain ⟨hjB, hjD⟩ := mem_filter.mp hj
        refine mem_sdiff.mpr ⟨hjB, fun hjU => ?_⟩
        have hAtt := chosen_column_attachment_bound hInd hjU
        have hd := outsideDegree_B_le_three hjB
        rw [degree_outside] at hjD
        change attachments rows univ j ≤ 5 - O.card at hAtt
        omega
      exact (card_le_card hSub).trans (by omega)
    rcases hLayout with hAll | ⟨hFour, hThree, hZero, hDZero, hCut⟩
    · change O = univ at hAll
      have hFive : O.card = 5 := by rw [hAll, card_univ, Fintype.card_fin]
      refine ⟨fun i => ?_, hHotBound (by omega)⟩
      by_cases hA5 : (5 : Outside) ∈ rows i
      · exact (card_le_card (A5_row_subset rows h.degree h.independentRows i hA5)).trans (by decide)
      · have hRow : rows i ⊆ Q := by
          intro j hj
          have hjB := (mem_insert.mp (row_sub_unsaturated rows h.degree i hj)).resolve_left (fun heq => hA5 (heq ▸ hj))
          have hi : i ∈ O := by rw [hAll]; exact mem_univ _
          exact mem_sdiff.mpr ⟨hjB, fun hjU => unattached_in_chosen_old hInd hi hjU hj⟩
        exact (card_le_card hRow).trans (by omega)
    · change O.card = 4 at hFour
      change U.card = 3 at hThree
      refine ⟨fun i => ?_, hHotBound (by omega)⟩
      by_cases hi : i ∈ O
      · exact (old_def_zero_width rows O d hDef hDZero i hi).trans (by decide)
      · by_cases hA5 : (5 : Outside) ∈ rows i
        · exact (card_le_card (A5_row_subset rows h.degree h.independentRows i hA5)).trans (by decide)
        · have hRow : rows i ⊆ U := by
            intro j hj
            have hjB := (mem_insert.mp (row_sub_unsaturated rows h.degree i hj)).resolve_left (fun heq => hA5 (heq ▸ hj))
            by_contra hjU
            exact omitted_old_no_regular rows O U h.degree hU hThree hZero hCut hi
              (mem_sdiff.mpr ⟨hjB, hjU⟩) hj
          exact (card_le_card hRow).trans hThree.le
  · obtain ⟨hAll, hZero, _, _⟩ := mixed_layout rows S d h.degree hDef hRoot hPair hPrice
    change O = univ at hAll
    have hWidths (i : Old) : (rows i).card ≤ 1 :=
      old_def_zero_width rows O d hDef hZero i (hAll.symm ▸ mem_univ i)
    refine ⟨fun i => (hWidths i).trans (by decide), ?_⟩
    have hTot : (∑ j ∈ B, attachments rows univ j) ≤ 5 := by
      rw [← attachment_cut]
      simpa using (sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (hWidths i) :
        (∑ i : Old, (rows i ∩ B).card) ≤ ∑ _ : Old, 1)
    have hByHot : 2 * (hotColumns rows).card ≤ ∑ j ∈ B, attachments rows univ j := by
      calc
        _ = ∑ j ∈ hotColumns rows, (2 : Nat) := by simp [Nat.mul_comm]
        _ ≤ ∑ j ∈ hotColumns rows, attachments rows univ j := by
          apply sum_le_sum
          intro j hj
          obtain ⟨hb, hdeg⟩ := mem_filter.mp hj
          rw [degree_outside] at hdeg
          have hThree := outsideDegree_B_le_three hb
          omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    omega

end Erdos151.Order67.RootCoverageGroup408
