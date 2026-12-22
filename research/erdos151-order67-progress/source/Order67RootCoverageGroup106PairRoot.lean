import Order67RootCoverageGroup106BProfile

/-! In the two remaining old-row layouts, a small outside-only table
contradicts the rank at the distinguished grade-ten root. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open RootCoverageGroup398 (B A regular rootVertex oldVertex outsideVertex oldSelected outsideSelected sum_selected old_part_card attachments)
open scoped BigOperators

private def sideShape (U : Finset Outside) : Prop := U ⊆ B ∨ U ⊆ insert 0 A
private instance (U : Finset Outside) : Decidable (sideShape U) := by
  unfold sideShape
  infer_instance

private def outsideRootPrice (U Q : Finset Outside) : Nat :=
  (∑ j ∈ U, spokeDeficit (outsideDegree j)) +
    ∑ j ∈ univ \ U, (2 - (outsideCross U j + if j ∈ Q then 2 else 0))

private theorem empty_table : ∀ U : Finset Outside, sideShape U →
    (U.card = 0 → 16 ≤ outsideRootPrice U ∅) ∧
    (U.card = 1 → 12 ≤ outsideRootPrice U ∅) ∧
    (U.card = 2 → 8 ≤ outsideRootPrice U ∅) ∧
    (U.card = 3 → 6 ≤ outsideRootPrice U ∅) ∧
    (U.card = 4 → 5 ≤ outsideRootPrice U ∅) := by decide +kernel

private def pairTable (Q : Finset Outside) : Prop :=
  ∀ U : Finset Outside, sideShape U → Disjoint U Q →
    (U.card = 4 → 6 ≤ outsideRootPrice U Q) ∧ (U.card = 0 → 12 ≤ outsideRootPrice U Q) ∧
    (U.card = 1 → 8 ≤ outsideRootPrice U Q) ∧
    (U.card = 2 → 4 ≤ outsideRootPrice U Q) ∧
    (U.card = 3 → 2 ≤ outsideRootPrice U Q)

private instance (Q : Finset Outside) : Decidable (pairTable Q) := by
  unfold pairTable
  infer_instance

private theorem pair_12 : pairTable {1, 2} := by decide +kernel
private theorem pair_13 : pairTable {1, 3} := by decide +kernel
private theorem pair_14 : pairTable {1, 4} := by decide +kernel
private theorem pair_23 : pairTable {2, 3} := by decide +kernel
private theorem pair_24 : pairTable {2, 4} := by decide +kernel
private theorem pair_34 : pairTable {3, 4} := by decide +kernel

private theorem pair_table (Q : Finset Outside) (hQ : Q ⊆ regular) (hTwo : Q.card = 2) :
    pairTable Q := by
  have h : ∀ Q : Finset Outside, Q ⊆ regular → Q.card = 2 →
      Q = {1, 2} ∨ Q = {1, 3} ∨ Q = {1, 4} ∨ Q = {2, 3} ∨ Q = {2, 4} ∨ Q = {3, 4} := by
    decide +kernel
  rcases h Q hQ hTwo with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_12
  · exact pair_13
  · exact pair_14
  · exact pair_23
  · exact pair_24
  · exact pair_34

def pairLayout (rows : Rows) (Q : Finset Outside) : Prop :=
  Q ⊆ regular ∧ Q.card = 2 ∧ (∀ i, rows i ⊆ Q) ∧ 2 ≤ (univ.filter fun i : Old => Q ⊆ rows i).card

private theorem root_cost_lower (rows : Rows) (S : Finset Vertex) (Q : Finset Outside)
    (hRoot : rootVertex ∉ S) (hSub : ∀ i, rows i ⊆ Q)
    (hAside : Disjoint (outsideSelected S) Q) :
    oldDef (oldSelected S) (fun v => spokeDeficit (neighbors outside rows v).card) +
      outsideRootPrice (outsideSelected S) Q ≤ cost outside rows true S := by
  let U := outsideSelected S
  let O := oldSelected S
  let D := (univ \ S).erase rootVertex
  let d := fun v => spokeDeficit (neighbors outside rows v).card
  let s := fun v => 2 - (S ∩ neighbors outside rows v).card
  have hPrice : cost outside rows true S = (∑ v ∈ S, d v) + ∑ v ∈ D, s v := by
    have hRootNum : rootVertex = 13 := by decide +kernel
    have hFilter : (univ \ S).filter (fun i => true = false ∨ i ≠ 13) = D := by
      ext v
      simp [D, hRootNum, and_comm]
    simp only [cost, d, s, hFilter]
  have hNone (J : Finset Old) (j : Outside) (hj : j ∉ Q) : attachments rows J j = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun i hi => hj (hSub i (mem_filter.mp hi).2)
  have hD := sum_selected S d
  rw [if_neg hRoot, Nat.zero_add] at hD
  have hOutDef : (∑ j ∈ U, d (outsideVertex j)) = ∑ j ∈ U, spokeDeficit (outsideDegree j) := by
    apply sum_congr rfl
    intro j hj
    dsimp [d]
    rw [degree_outside, hNone univ j (Finset.disjoint_left.mp hAside hj), Nat.add_zero]
  change (∑ v ∈ S, d v) = oldDef O d + ∑ j ∈ U, d (outsideVertex j) at hD
  rw [hOutDef] at hD
  have hSelectedD : outsideSelected D = univ \ U := by
    ext j
    simp [outsideSelected, D, U]
  have hS := sum_selected D s
  rw [hSelectedD, if_neg (notMem_erase rootVertex _), Nat.zero_add] at hS
  have hShort : (∑ j ∈ univ \ U, (2 - (outsideCross U j + if j ∈ Q then 2 else 0))) ≤
      ∑ j ∈ univ \ U, s (outsideVertex j) := by
    apply sum_le_sum
    intro j _
    by_cases hj : j ∈ Q
    · rw [if_pos hj]
      omega
    · dsimp [s]
      rw [if_neg hj, cross_outside, hNone O j hj, Nat.add_zero]
  unfold outsideRootPrice
  change oldDef O d + ((∑ j ∈ U, spokeDeficit (outsideDegree j)) +
    ∑ j ∈ univ \ U, (2 - (outsideCross U j + if j ∈ Q then 2 else 0))) ≤ _
  omega

private theorem oldVertex_number (i : Old) : oldVertex i = (Fin.castAdd 8 i).castSucc := by
  apply (rootMaskLabelEquiv 5 8).injective
  simp [oldVertex]

private theorem outsideVertex_number (j : Outside) : outsideVertex j = (Fin.natAdd 5 j).castSucc := by
  apply (rootMaskLabelEquiv 5 8).injective
  change (rootMaskLabelEquiv 5 8) ((rootMaskLabelEquiv 5 8).symm (some (.inr j))) = _
  rw [Equiv.apply_symm_apply, rootMaskLabelEquiv_outside]

/-- Both layouts permitted by the actual XII fail the centered root rank. -/
theorem root_layout_impossible {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses outside rows selected rank)
    (hLayout : (∀ i, rows i = ∅) ∨ ∃ Q, pairLayout rows Q) : False := by
  let S := selected true
  let U := outsideSelected S
  let O := oldSelected S
  let d := fun v => spokeDeficit (neighbors outside rows v).card
  have hRoot : rootVertex ∉ S := by
    have he : rootVertex = 13 := by decide +kernel
    exact he.symm ▸ h.rootOmitted
  have hInd : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j := h.independent true
  have hIndU : ∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j := fun i hi j hj ha =>
    hInd _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha)
  have hKind : sideShape U := outsideSupportKind U hIndU
  have hOld : O.card = (RootCoverageCircuit.rootRanks rank).1 := by
    simpa only [O, oldSelected, oldVertex_number, RootCoverageCircuit.oldCount] using h.rootOld
  have hOut : U.card = (RootCoverageCircuit.rootRanks rank).2.1 := by
    simpa only [U, outsideSelected, outsideVertex_number, RootCoverageCircuit.outsideCount] using h.rootOutside
  have hRank : cost outside rows true S ≤ (RootCoverageCircuit.rootRanks rank).2.2 := h.rootCost
  rcases hLayout with hEmpty | ⟨Q, hQ, hTwo, hSub, hFull⟩
  · have hPrice := root_cost_lower rows S (∅ : Finset Outside) hRoot
      (fun i => by rw [hEmpty i]) (by simp)
    change oldDef O d + outsideRootPrice U ∅ ≤ _ at hPrice
    obtain ⟨h0, h1, h2, h3, h4⟩ := empty_table U hKind
    fin_cases rank
    · have hLower := h0 hOut
      change cost outside rows true S ≤ 10 at hRank
      omega
    · have hLower := h2 hOut
      change cost outside rows true S ≤ 4 at hRank
      omega
    · have hLower := h1 hOut
      change cost outside rows true S ≤ 5 at hRank
      omega
    · have hLower := h2 hOut
      change cost outside rows true S ≤ 5 at hRank
      omega
    · have hLower := h4 hOut
      change cost outside rows true S ≤ 0 at hRank
      omega
    · have hLower := h3 hOut
      change cost outside rows true S ≤ 1 at hRank
      omega
    · have hLower := h4 hOut
      change cost outside rows true S ≤ 1 at hRank
      omega
  · let F := univ.filter fun i : Old => Q ⊆ rows i
    have hParts := card_sdiff_add_card_inter O F
    have hOutsideF : (O \ F).card ≤ 3 := by
      have hSize := old_part_card F
      have hLE : (O \ F).card ≤ (univ \ F).card :=
        card_le_card fun j hj => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2⟩
      change 2 ≤ F.card at hFull
      omega
    have hO4 : 4 ≤ O.card := by
      fin_cases rank <;> norm_num [RootCoverageCircuit.rootRanks] at hOld ⊢ <;> omega
    have hFPos : (O ∩ F).Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hFPos
    have hDisj : Disjoint U Q := Finset.disjoint_left.mpr fun j hj hQj =>
      hInd _ (mem_filter.mp (mem_inter.mp hi).1).2 _ (mem_filter.mp hj).2
        ((adj_old_outside rows i j).mpr ((mem_filter.mp (mem_inter.mp hi).2).2 hQj))
    have hOldD : O.card - 3 ≤ oldDef O d := by
      have hSum : (O ∩ F).card ≤ oldDef O d := by
        calc
          _ = ∑ _ ∈ O ∩ F, (1 : Nat) := by simp
          _ ≤ ∑ j ∈ O ∩ F, d (oldVertex j) := by
            apply sum_le_sum
            intro j hj
            have hEq : rows j = Q := Subset.antisymm (hSub j) (mem_filter.mp (mem_inter.mp hj).2).2
            dsimp [d]
            rw [degree_old, hEq, hTwo]
            decide
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _)
      omega
    have hPrice := root_cost_lower rows S Q hRoot hSub hDisj
    change oldDef O d + outsideRootPrice U Q ≤ _ at hPrice
    obtain ⟨h4, h0, h1, h2, h3⟩ := pair_table Q hQ hTwo U hKind hDisj
    fin_cases rank
    · have hLower := h0 hOut
      change cost outside rows true S ≤ 10 at hRank
      omega
    · have hLower := h2 hOut
      change O.card = 4 at hOld
      change cost outside rows true S ≤ 4 at hRank
      omega
    · have hLower := h1 hOut
      change cost outside rows true S ≤ 5 at hRank
      omega
    · have hLower := h2 hOut
      change O.card = 5 at hOld
      change cost outside rows true S ≤ 5 at hRank
      omega
    · have hLower := h4 hOut
      change cost outside rows true S ≤ 0 at hRank
      omega
    · have hLower := h3 hOut
      change cost outside rows true S ≤ 1 at hRank
      omega
    · have hLower := h4 hOut
      change cost outside rows true S ≤ 1 at hRank
      omega

end Erdos151.Order67.RootCoverageGroup106
