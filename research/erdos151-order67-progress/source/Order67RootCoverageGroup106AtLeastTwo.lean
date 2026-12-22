import Order67RootCoverageGroup106Packing

/-! A global XII must take at least two regular outside vertices. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors spokeDeficit)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected
  attachments attachment_cut B_part_card B A regular A_card)

private theorem one_regular_table : ∀ U : Finset Outside, U ⊆ B → (U ∩ regular).card = 1 →
    (∑ j ∈ univ \ U, (2 - outsideCross U j)) = (if (0 : Outside) ∈ U then 9 else 11) ∧
      ((0 : Outside) ∈ U → U.card = 2) := by decide +kernel

private theorem chosen_old_miss {rows : Rows} {S : Finset Vertex}
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    {i : Old} (hi : i ∈ oldSelected S) : Disjoint (rows i) (outsideSelected S) := by
  apply Finset.disjoint_left.mpr
  intro j hj hu
  exact hInd _ (mem_filter.mp hi).2 _ (mem_filter.mp hu).2 ((adj_old_outside rows i j).mpr hj)

theorem global_support_two_regular (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hWidth : 6 ≤ S.card) (hBudget : globalPrice rows S d ≤ 4) : 2 ≤ (outsideSelected S ∩ regular).card := by
  obtain ⟨hRoot, hB⟩ := global_support_B rows S d hDegree hD hInd hWidth hBudget
  have hReg := card_pos.mpr (global_support_meets_regular rows S d hDegree hD hInd hWidth hBudget)
  let U := outsideSelected S
  let O := oldSelected S
  let D := oldDef O d
  let P := outsideShort rows O U
  let L := ∑ j ∈ univ \ U, attachments rows O j
  change 0 < (U ∩ regular).card at hReg
  change 2 ≤ (U ∩ regular).card
  by_contra! hSmall
  have hOne : (U ∩ regular).card = 1 := by omega
  have hTable := one_regular_table U hB hOne
  have hDef : 1 ≤ outsideDef U d := by
    obtain ⟨j, hj⟩ := card_pos.mp hReg
    have hd := hD (outsideVertex j)
    have hjR := (mem_inter.mp hj).2
    have hj0 : j ≠ 0 := (mem_erase.mp hjR).1
    rw [degree_outside, outsideDegree_eq, if_neg hj0, if_pos hjR] at hd
    have hl : 1 ≤ d (outsideVertex j) := (deficit_mono (Nat.le_add_right (3 : Nat) _)).trans hd
    exact hl.trans (single_le_sum (f := fun a => d (outsideVertex a))
      (fun _ _ => Nat.zero_le _) (mem_inter.mp hj).1)
  have hPrice := global_price_lower rows S d hRoot
  change D + outsideDef U d + P + oldShort rows O U ≤ _ at hPrice
  have hBudget' : D + P ≤ 3 := by omega
  have hLower : (if (0 : Outside) ∈ U then 9 else 11) ≤ L + P := by
    change (if (0 : Outside) ∈ U then 9 else 11) ≤
      (∑ j ∈ univ \ U, attachments rows O j) + ∑ j ∈ univ \ U,
        (2 - (outsideCross U j + attachments rows O j))
    rw [← hTable.1, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by omega
  have hO : O.card ≤ 5 := by simpa using card_le_univ O
  by_cases h0 : (0 : Outside) ∈ U
  · rw [if_pos h0] at hLower
    have hQ : (B \ U).card = 3 := by
      have hParts := B_part_card hB
      have ht := hTable.2 h0
      change (B \ U).card + U.card = 5 at hParts
      omega
    have hRows3 (i : Old) (hi : i ∈ O) : (rows i).card ≤ 3 := by
      have hMiss := chosen_old_miss hInd hi
      rcases outsideSupportKind (rows i) (hRows i) with hInB | hInA
      · have hSub : rows i ⊆ B \ U := fun j hj => mem_sdiff.mpr
          ⟨hInB hj, Finset.disjoint_left.mp hMiss hj⟩
        rw [← hQ]
        exact card_le_card hSub
      · have hSub : rows i ⊆ A := by
          intro j hj
          exact (mem_insert.mp (hInA hj)).resolve_left (fun he => Finset.disjoint_left.mp hMiss hj (he.symm ▸ h0))
        exact (card_le_card hSub).trans A_card.le
    have hBound : L ≤ O.card + D := by
      change (∑ j ∈ univ \ U, attachments rows O j) ≤ O.card + ∑ i ∈ O, d (oldVertex i)
      rw [← attachment_cut]
      calc
        _ ≤ ∑ i ∈ O, (1 + d (oldVertex i)) := by
          apply sum_le_sum
          intro i hi
          have hw := hRows3 i hi
          have hDef := (old_defs_point rows O d hD i hi).1
          have hSub : (rows i ∩ (univ \ U)).card ≤ (rows i).card := card_le_card inter_subset_left
          unfold spokeDeficit at hDef
          split at hDef <;> (try split at hDef) <;> omega
        _ = _ := by simp [sum_add_distrib]
    omega
  · rw [if_neg h0] at hLower
    have hBound : 2 * L ≤ 2 * O.card + 3 * D := by
      change 2 * (∑ j ∈ univ \ U, attachments rows O j) ≤ 2 * O.card + 3 * ∑ i ∈ O, d (oldVertex i)
      rw [← attachment_cut, mul_sum]
      calc
        _ ≤ ∑ i ∈ O, (2 + 3 * d (oldVertex i)) := by
          apply sum_le_sum
          intro i hi
          have hd := hDegree (oldVertex i)
          rw [degree_old] at hd
          have hDef := (old_defs_point rows O d hD i hi).1
          have hSub : (rows i ∩ (univ \ U)).card ≤ (rows i).card := card_le_card inter_subset_left
          unfold spokeDeficit at hDef
          split at hDef <;> (try split at hDef) <;> omega
        _ = _ := by simp [sum_add_distrib, mul_sum, Nat.mul_comm]
    omega

end Erdos151.Order67.RootCoverageGroup106
