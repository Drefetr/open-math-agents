import Order67RootCoverageGroup398Packing

/-! Projection of the physical incidence sums to the five-column
arithmetic test at topology 398. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open scoped BigOperators

theorem selected_attachment_bound {rows : Rows} {S : Finset Vertex}
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    {j : Outside} (hj : j ∈ outsideSelected S) :
    attachments rows univ j ≤ 5 - (oldSelected S).card := by
  rw [← old_part_card]
  apply card_le_card
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
    unattached_in_chosen_old hInd h hj (mem_filter.mp hi).2⟩

private theorem old_short_sum (rows : Rows) (O : Finset Old) (U : Finset Outside) :
    2 * (5 - O.card) ≤ oldShort rows O U + ∑ j ∈ U, attachments rows univ j := by
  have hAtt : (∑ i ∈ univ \ O, (rows i ∩ U).card) ≤ ∑ j ∈ U, attachments rows univ j := by
    rw [attachment_cut]
    exact sum_le_sum fun j _ => card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  have hBoth : 2 * (5 - O.card) ≤ oldShort rows O U + ∑ i ∈ univ \ O, (rows i ∩ U).card := by
    rw [oldShort, ← sum_add_distrib, ← old_part_card]
    simpa [Nat.mul_comm] using sum_le_sum (s := univ \ O)
      (fun i _ => show 2 ≤ (2 - (rows i ∩ U).card) + (rows i ∩ U).card by omega)
  omega

private theorem attached_selected_split (rows : Rows) (U : Finset Outside) :
    (∑ j ∈ U, attachments rows univ j) =
      (∑ j ∈ U.erase 0, attachments rows univ j) +
        if (0 : Outside) ∈ U then attachments rows univ 0 else 0 := by
  by_cases hz : (0 : Outside) ∈ U
  · rw [if_pos hz, sum_erase_add U (attachments rows univ) hz]
  · rw [if_neg hz, erase_eq_of_notMem hz, Nat.add_zero]

private theorem old_short_at_one (rows : Rows) (O : Finset Old) (U : Finset Outside) (hi : O.card < 5) :
    2 - ((U.erase 0).filter fun j => 0 < attachments rows univ j).card -
      (if (0 : Outside) ∈ U then 1 else 0) ≤ oldShort rows O U := by
  obtain ⟨i, hiO⟩ := card_pos.mp (show 0 < (univ \ O).card by rw [old_part_card]; omega)
  let X := rows i ∩ U
  let T := (U.erase 0).filter fun j => 0 < attachments rows univ j
  have hSub : X.erase 0 ⊆ T := by
    intro j hj
    obtain ⟨h0, hX⟩ := mem_erase.mp hj
    obtain ⟨hr, hU⟩ := mem_inter.mp hX
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h0, hU⟩,
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hr⟩⟩⟩
  have hX : X.card ≤ T.card + if (0 : Outside) ∈ U then 1 else 0 := by
    have hCard := card_le_card hSub
    by_cases h0 : (0 : Outside) ∈ X
    · have h0U := (mem_inter.mp h0).2
      rw [card_erase_of_mem h0] at hCard
      rw [if_pos h0U]
      have hPos := card_pos.mpr ⟨0, h0⟩
      omega
    · rw [erase_eq_of_notMem h0] at hCard
      exact hCard.trans (Nat.le_add_right _ _)
  have hPoint := single_le_sum (f := fun j => 2 - (rows j ∩ U).card)
    (fun _ _ => Nat.zero_le _) hiO
  change 2 - X.card ≤ oldShort rows O U at hPoint
  change 2 - T.card - (if (0 : Outside) ∈ U then 1 else 0) ≤ _
  omega

private theorem regular_price (rows : Rows) (d : Vertex → Nat)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    {j : Outside} (hj : j ∈ regular) :
    1 + (if 0 < attachments rows univ j then 1 else 0) ≤ d (outsideVertex j) := by
  have h := hD (outsideVertex j)
  obtain ⟨h0, hB⟩ := mem_erase.mp hj
  rw [degree_outside, outsideDegree_eq, if_neg h0, if_pos hB] at h
  unfold spokeDeficit at h
  split at h <;> (try split at h) <;> split <;> omega

private theorem special_price (k : Nat) : spokeDeficit (1 + k) = min 2 (k - 1) := by
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hCases with rfl | rfl | rfl | hk
  · decide
  · decide
  · decide
  · simp [spokeDeficit, show ¬ 1 + k < 3 by omega, show ¬ 1 + k < 4 by omega,
      min_eq_left (show 2 ≤ k - 1 by omega)]

theorem selected_B_price (rows : Rows) (U : Finset Outside) (d : Vertex → Nat) (hU : U ⊆ B)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v) :
    U.card - (if (0 : Outside) ∈ U then 1 else 0) +
      ((U.erase 0).filter fun j => 0 < attachments rows univ j).card +
      min 2 ((if (0 : Outside) ∈ U then attachments rows univ 0 else 0) - 1) ≤ outsideDef U d := by
  let R := U.erase 0
  have hOrdinary : R.card + (R.filter fun j => 0 < attachments rows univ j).card ≤ outsideDef R d := by
    calc
      _ = ∑ j ∈ R, (1 + if 0 < attachments rows univ j then 1 else 0) := by
        rw [sum_add_distrib, ← sum_filter]
        simp
      _ ≤ _ := sum_le_sum (fun j hj => regular_price rows d hD
        (mem_erase.mpr ⟨(mem_erase.mp hj).1, hU (mem_erase.mp hj).2⟩))
  have hD0 := hD (outsideVertex 0)
  rw [degree_outside, show outsideDegree 0 = 1 by decide +kernel, special_price] at hD0
  by_cases h0 : (0 : Outside) ∈ U
  · rw [if_pos h0, if_pos h0]
    have hParts := sum_erase_add U (fun j => d (outsideVertex j)) h0
    change outsideDef R d + d (outsideVertex 0) = outsideDef U d at hParts
    have hCard : R.card = U.card - 1 := card_erase_of_mem h0
    change U.card - 1 + (R.filter fun j => 0 < attachments rows univ j).card +
      min 2 (attachments rows univ 0 - 1) ≤ _
    omega
  · rw [if_neg h0, if_neg h0]
    simp only [Nat.sub_zero, Nat.zero_sub, min_eq_right (Nat.zero_le _), Nat.add_zero]
    simpa only [R, erase_eq_of_notMem h0] using hOrdinary

private theorem B_outside_short (rows : Rows) (O : Finset Old) (U : Finset Outside)
    (hU : U ⊆ B) (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5) :
    (2 * (5 - U.card) - ∑ j ∈ B \ U, attachments rows O j) + (2 - U.card) +
      (4 - (2 * (U.card - (if (0 : Outside) ∈ U then 1 else 0)) +
        ∑ j ∈ weakA, attachments rows O j)) ≤ outsideShort rows O U := by
  let Q := B \ U
  let X := U.card - if (0 : Outside) ∈ U then 1 else 0
  have hPartition : univ \ U = (B \ U) ∪ A := by
    ext j
    have hDisj : j ∈ A → j ∉ U := fun hjA hu => Finset.disjoint_left.mp disjoint_sides (hU hu) hjA
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hj
      exact (isOutsideSplit j).elim (fun h => Or.inl ⟨h, hj⟩) Or.inr
    · exact fun h => h.elim And.right hDisj
  have hDisj : Disjoint (B \ U) A := disjoint_sides.mono_left sdiff_subset
  unfold outsideShort
  rw [hPartition, sum_union hDisj, A_eq, sum_insert (by decide : (7 : Outside) ∉ weakA)]
  have h7 := attachment_le rows hDegree O 7
  have h70 : attachments rows O 7 = 0 := Nat.eq_zero_of_le_zero (by
    simpa only [show outsideCap 7 = 0 by decide +kernel] using h7)
  rw [cross_B_seven hU, h70, Nat.add_zero]
  have hLeft : (∑ j ∈ Q, (2 - (outsideCross U j + attachments rows O j))) =
      ∑ j ∈ Q, (2 - attachments rows O j) :=
    sum_congr rfl fun j hj => by rw [cross_B_same hU (mem_sdiff.mp hj).1, Nat.zero_add]
  have hWeak : (∑ j ∈ weakA, (2 - (outsideCross U j + attachments rows O j))) =
      ∑ j ∈ weakA, (2 - (X + attachments rows O j)) :=
    sum_congr rfl fun j hj => by rw [cross_B_weakA hU hj]
  change (2 * (5 - U.card) - ∑ j ∈ Q, attachments rows O j) + (2 - U.card) +
    (4 - (2 * X + ∑ j ∈ weakA, attachments rows O j)) ≤
      (∑ j ∈ Q, (2 - (outsideCross U j + attachments rows O j))) +
      ((2 - U.card) + ∑ j ∈ weakA, (2 - (outsideCross U j + attachments rows O j)))
  rw [hLeft, hWeak]
  have hQCard : Q.card + U.card = 5 := B_part_card hU
  have hLeft' : 2 * Q.card ≤
      (∑ j ∈ Q, (2 - attachments rows O j)) + ∑ j ∈ Q, attachments rows O j := by
    rw [← sum_add_distrib]
    simpa [Nat.mul_comm] using sum_le_sum (s := Q)
      (fun j _ => show 2 ≤ (2 - attachments rows O j) + attachments rows O j by omega)
  have hWeak' : 4 ≤ (∑ j ∈ weakA, (2 - (X + attachments rows O j))) +
      (2 * X + ∑ j ∈ weakA, attachments rows O j) := by
    calc
      _ = ∑ _ ∈ weakA, (2 : Nat) := by simp [weakA_card]
      _ ≤ ∑ j ∈ weakA, ((2 - (X + attachments rows O j)) + (X + attachments rows O j)) :=
        sum_le_sum fun _ _ => by omega
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, weakA_card]
  omega

theorem small_old_attachments (rows : Rows) (O : Finset Old) (Q : Finset Outside)
    (d : Vertex → Nat) (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hSmall : oldDef O d ≤ 1) :
    (∑ j ∈ Q, attachments rows O j) ≤ O.card + oldDef O d := by
  rw [← attachment_cut]
  calc
    _ ≤ ∑ i ∈ O, (1 + d (oldVertex i)) := by
      apply sum_le_sum
      intro i hi
      have hCard : (rows i ∩ Q).card ≤ (rows i).card := card_le_card inter_subset_left
      obtain ⟨hd, hle⟩ := old_defs_point rows O d hD i hi
      unfold spokeDeficit at hd
      split at hd <;> (try split at hd) <;> omega
    _ = _ := by simp [oldDef, sum_add_distrib]

theorem Q_weak_attachments (rows : Rows) (O : Finset Old) (Q : Finset Outside)
    (hQ : Q ⊆ B) :
    (∑ j ∈ Q, attachments rows O j) + (∑ j ∈ weakA, attachments rows O j) =
      ∑ i ∈ O, (rows i ∩ (Q ∪ weakA)).card := by
  have hWeak : weakA ⊆ A := by decide +kernel
  rw [attachment_cut, sum_union (disjoint_sides.mono hQ hWeak)]

private theorem small_old_weak_attachments (rows : Rows) (O : Finset Old) (Q : Finset Outside)
    (hQ : Q ⊆ B) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hSmall : oldDef O d ≤ 2) :
    (∑ j ∈ Q, attachments rows O j) + (∑ j ∈ weakA, attachments rows O j) ≤
      O.card + oldDef O d + 1 := by
  rw [Q_weak_attachments rows O Q hQ]
  have hSum : (∑ i ∈ O, 2 * (rows i ∩ (Q ∪ weakA)).card) ≤ ∑ i ∈ O, (2 + 3 * d (oldVertex i)) := by
    apply sum_le_sum
    intro i hi
    have hCard : (rows i ∩ (Q ∪ weakA)).card ≤ (rows i).card := card_le_card inter_subset_left
    have hWidth := hDegree (oldVertex i)
    rw [degree_old] at hWidth
    have hd := (old_defs_point rows O d hD i hi).1
    unfold spokeDeficit at hd
    split at hd <;> (try split at hd) <;> omega
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hSum
  change 2 * (∑ i ∈ O, (rows i ∩ (Q ∪ weakA)).card) ≤ O.card * 2 + 3 * oldDef O d at hSum
  omega

private theorem two_B_weak_attachments (rows : Rows) (O : Finset Old) (U : Finset Outside)
    (hU : U ⊆ B) (hTwo : U.card = 2) (hSpecial : (0 : Outside) ∈ U) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k) :
    (∑ j ∈ B \ U, attachments rows O j) + (∑ j ∈ weakA, attachments rows O j) ≤ O.card + oldDef O d := by
  let Q := B \ U
  have hQ : Q.card + U.card = 5 := B_part_card hU
  change (∑ j ∈ Q, attachments rows O j) + (∑ j ∈ weakA, attachments rows O j) ≤ _
  rw [Q_weak_attachments rows O Q sdiff_subset]
  calc
    _ ≤ ∑ i ∈ O, (1 + d (oldVertex i)) := by
      apply sum_le_sum
      intro i hi
      let X := rows i ∩ (Q ∪ weakA)
      have hMax : X.card ≤ 3 := by
        by_cases hWeak : (rows i ∩ weakA).Nonempty
        · obtain ⟨k, hk⟩ := hWeak
          have hSub := weakA_row_subset rows hDegree hRows (mem_inter.mp hk).1 (mem_inter.mp hk).2
          have hX : X ⊆ weakA := by
            intro j hj
            obtain ⟨hjR, hjQ⟩ := mem_inter.mp hj
            rcases mem_union.mp hjQ with hjQ | hjA
            · have hjT := hSub hjR
              simp only [mem_insert, mem_singleton] at hjT
              rcases hjT with rfl | rfl | rfl
              · exact False.elim ((mem_sdiff.mp hjQ).2 hSpecial)
              · exact False.elim ((show (5 : Outside) ∉ B by decide) (mem_sdiff.mp hjQ).1)
              · exact False.elim ((show (6 : Outside) ∉ B by decide) (mem_sdiff.mp hjQ).1)
            · exact hjA
          exact (card_le_card hX).trans (by decide +kernel)
        · have hX : X ⊆ Q := by
            intro j hj
            obtain ⟨hjR, hjQ⟩ := mem_inter.mp hj
            exact (mem_union.mp hjQ).resolve_right fun hj' =>
              hWeak ⟨j, mem_inter.mpr ⟨hjR, hj'⟩⟩
          exact (card_le_card hX).trans (by omega)
      have hCard : X.card ≤ (rows i).card := card_le_card inter_subset_left
      have hd := (old_defs_point rows O d hD i hi).1
      unfold spokeDeficit at hd
      change X.card ≤ _
      split at hd <;> (try split at hd) <;> omega
    _ = _ := by simp [oldDef, sum_add_distrib]

/-- The global B-side support either selects all five old vertices or has
one omitted old vertex in one of the two tightly budgeted ranks. -/
theorem B_support_layout (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hRoot : rootVertex ∉ S) (hU : outsideSelected S ⊆ B)
    (hWidth : 6 ≤ S.card) (hBudget : globalPrice rows S d ≤ 4) :
    let O := oldSelected S
    let U := outsideSelected S
    let D := oldDef O d
    let L := ∑ j ∈ B \ U, attachments rows O j
    2 ≤ U.card ∧ (O = univ ∨ (O.card = 4 ∧ (0 : Outside) ∈ U ∧
      ((U.card = 3 ∧ D ≤ 1 ∧ 3 + D ≤ L) ∨ (U.card = 4 ∧ D = 0 ∧ 2 ≤ L)))) := by
  let O := oldSelected S
  let U := outsideSelected S
  let Q := B \ U
  let R := U.erase 0
  let T := R.filter fun j => 0 < attachments rows univ j
  let e : Nat := if (0 : Outside) ∈ U then 1 else 0
  let b := if (0 : Outside) ∈ U then attachments rows univ 0 else 0
  let a := ∑ j ∈ weakA, attachments rows O j
  let D := oldDef O d
  let L := ∑ j ∈ Q, attachments rows O j
  let V := ∑ j ∈ R, attachments rows univ j
  let s := oldShort rows O U
  have hOCard : O.card ≤ 5 := by simpa using card_le_univ O
  have hUCard : U.card ≤ 5 := (card_le_card hU).trans B_card.le
  have he : e ≤ 1 ∧ e ≤ U.card := by
    unfold e
    split
    · exact ⟨le_rfl, card_pos.mpr ⟨0, by assumption⟩⟩
    · exact ⟨by decide, Nat.zero_le _⟩
  have ha : a ≤ 2 := by
    unfold a
    calc
      _ ≤ ∑ _ ∈ weakA, (1 : Nat) := by
        apply sum_le_sum
        intro j hj
        have hc : ∀ j ∈ weakA, outsideCap j = 1 := by decide +kernel
        exact (attachment_le rows hDegree O j).trans (hc j hj).le
      _ = _ := by simp [weakA_card]
  have hSplit : S.card = (if rootVertex ∈ S then 1 else 0) + O.card + U.card := selected_card S
  rw [if_neg hRoot, Nat.zero_add] at hSplit
  have hSize : 6 ≤ O.card + U.card := hSplit ▸ hWidth
  have hRCard : R.card = U.card - e := by
    unfold R e
    by_cases hu : (0 : Outside) ∈ U <;> simp [hu, card_erase_of_mem]
  have ht : T.card ≤ U.card - e := (card_le_card (filter_subset _ _)).trans hRCard.le
  have hb : b ≤ 5 - O.card := by
    unfold b
    split
    · exact selected_attachment_bound hInd (by assumption)
    · exact Nat.zero_le _
  have hV : V ≤ T.card * (5 - O.card) := by
    have hFiltered : V = ∑ j ∈ T, attachments rows univ j := by
      unfold V T
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : 0 < attachments rows univ j
      · rw [if_pos hj]
      · rw [if_neg hj]
        omega
    rw [hFiltered]
    simpa using sum_le_sum (s := T) (fun j hj => selected_attachment_bound hInd
      (mem_of_mem_erase (mem_filter.mp hj).1))
  have hShort : 2 * (5 - O.card) ≤ s + V + b := by
    have hc := old_short_sum rows O U
    rw [attached_selected_split] at hc
    simpa only [s, V, b, R, Nat.add_assoc] using hc
  have hOldOmit (hi : O.card < 5) : 2 - (T.card + e) ≤ s := by
    have hc := old_short_at_one rows O U hi
    change 2 - T.card - e ≤ s at hc
    omega
  have hOutD : U.card - e + T.card + min 2 (b - 1) ≤ outsideDef U d :=
    selected_B_price rows U d hU hD
  have hOutS : (2 * (5 - U.card) - L) + (2 - U.card) + (4 - (2 * (U.card - e) + a)) ≤
      outsideShort rows O U := B_outside_short rows O U hU hDegree
  have hPrice := global_price_lower rows S d hRoot
  change D + outsideDef U d + outsideShort rows O U + s ≤ _ at hPrice
  have hBudget' : U.card - e + T.card + min 2 (b - 1) + D + s + (2 * (5 - U.card) - L) +
      (2 - U.card) + (4 - (2 * (U.card - e) + a)) ≤ 4 := by omega
  obtain ⟨hTwo, hKind⟩ := B_side_numeric O.card U.card e T.card b a D L V s
    hOCard hUCard he ha hSize hb ht
    (fun h => by simpa [h] using hV)
    (fun h => by simpa [h] using hV)
    (fun h => by simpa [h, Nat.mul_comm] using hV)
    (fun h => by simpa [h] using hV)
    hShort hOldOmit (small_old_attachments rows O Q d hD)
    (fun _ => small_old_weak_attachments rows O Q sdiff_subset d hDegree hD)
    (fun h heq => two_B_weak_attachments rows O U hU h (by
      by_contra h0
      have he0 : e = 0 := if_neg h0
      omega) d hDegree hD hRows)
    hBudget'
  refine ⟨hTwo, ?_⟩
  rcases hKind with hAll | ⟨hFour, hOne, hRest⟩
  · exact Or.inl (O.eq_univ_of_card (by simpa using hAll))
  · have hz : (0 : Outside) ∈ U := by
      by_contra hz
      have he0 : e = 0 := if_neg hz
      omega
    exact Or.inr ⟨hFour, hz, hRest⟩

end Erdos151.Order67.RootCoverageGroup398
