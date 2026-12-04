import Order67RootCoverageCircuit
import Order67RootCoverageAmbient
import Order67LabelledGlobalRaw
import Order67RootCoverageGroup409Singleton
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Global support structure for the complete bipartite outside topology 409. -/

namespace Erdos151.Order67.RootCoverageGroup409

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open RootCoverageAmbient (Bounds degreeSixLabel degreeSixLabel_neighbors degreeSixLabel_grade)
open scoped BigOperators

def outsideMask : Outside → Nat := ![224, 224, 224, 224, 224, 31, 31, 31]

def outside : SimpleGraph Outside where
  Adj i j := (outsideMask i).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel outside.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

def leftSide : Finset Outside := {0, 1, 2, 3, 4}

def rightSide : Finset Outside := univ \ leftSide

private def outsideNeighbors (j : Outside) : Finset Outside := univ.filter (outside.Adj j)

private def outsideDegree (j : Outside) : Nat := (outsideNeighbors j).card

private def outsideCap (j : Outside) : Nat := 5 - outsideDegree j

private def outsideCross (U : Finset Outside) (j : Outside) : Nat := (U ∩ outsideNeighbors j).card

private def actualDef (U : Finset Outside) (total : Outside → Nat) : Nat :=
  ∑ j ∈ U, spokeDeficit (outsideDegree j + total j)

private def actualShort (U : Finset Outside) (chosen : Outside → Nat) : Nat :=
  ∑ j ∈ univ \ U, (2 - (outsideCross U j + chosen j))

private theorem outside_adj_iff : ∀ j k, outside.Adj j k ↔
    (j ∈ leftSide ∧ k ∉ leftSide) ∨ (j ∉ leftSide ∧ k ∈ leftSide) := by
  decide +kernel

private theorem outside_degree_table : ∀ j,
    outsideDegree j = if j ∈ leftSide then 3 else 5 := by
  decide +kernel

private theorem left_card : leftSide.card = 5 := by decide +kernel
private theorem right_card : rightSide.card = 3 := by decide +kernel

private abbrev liftVertex := (rootMaskLabelEquiv 5 8).symm

private abbrev rootVertex : Vertex := liftVertex none

private abbrev oldVertex (i : Old) : Vertex := liftVertex (some (.inl i))

private abbrev outsideVertex (j : Outside) : Vertex := liftVertex (some (.inr j))

private def oldSelected (S : Finset Vertex) : Finset Old := univ.filter fun i => oldVertex i ∈ S

private def outsideSelected (S : Finset Vertex) : Finset Outside := univ.filter fun j => outsideVertex j ∈ S

private theorem adj_lift (rows : Rows) (i j : RootMaskVertex Old Outside) :
    (graph outside rows).Adj (liftVertex i) (liftVertex j) ↔ (rootMaskGraph outside rows).Adj i j := by
  simp only [graph, rootMaskFinGraph, SimpleGraph.comap_adj, Equiv.apply_symm_apply]

@[simp] private theorem adj_old_outside (rows : Rows) (i : Old) (j : Outside) :
    (graph outside rows).Adj (oldVertex i) (outsideVertex j) ↔ j ∈ rows i := by
  rw [adj_lift]
  rfl

@[simp] private theorem adj_outside_old (rows : Rows) (i : Old) (j : Outside) :
    (graph outside rows).Adj (outsideVertex j) (oldVertex i) ↔ j ∈ rows i := by
  rw [adj_lift]
  rfl

@[simp] private theorem adj_outside_outside (rows : Rows) (i j : Outside) :
    (graph outside rows).Adj (outsideVertex i) (outsideVertex j) ↔ outside.Adj i j := by
  rw [adj_lift]
  rfl

@[simp] private theorem adj_root_old (rows : Rows) (i : Old) : (graph outside rows).Adj rootVertex (oldVertex i) := by
  rw [adj_lift]
  trivial

@[simp] private theorem adj_old_root (rows : Rows) (i : Old) : (graph outside rows).Adj (oldVertex i) rootVertex :=
  (adj_root_old rows i).symm

@[simp] private theorem not_adj_outside_root (rows : Rows) (j : Outside) :
    ¬ (graph outside rows).Adj (outsideVertex j) rootVertex := by
  rw [adj_lift]
  exact id

@[simp] private theorem not_adj_old_old (rows : Rows) (i j : Old) :
    ¬ (graph outside rows).Adj (oldVertex i) (oldVertex j) := by
  rw [adj_lift]
  exact id

private theorem sum_vertex (f : Vertex → Nat) :
    (∑ v, f v) = f rootVertex + (∑ i, f (oldVertex i)) + ∑ j, f (outsideVertex j) := by
  rw [← Equiv.sum_comp liftVertex f]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Nat.add_assoc]

private theorem sum_selected (S : Finset Vertex) (f : Vertex → Nat) :
    (∑ v ∈ S, f v) = (if rootVertex ∈ S then f rootVertex else 0) +
      (∑ i ∈ oldSelected S, f (oldVertex i)) + ∑ j ∈ outsideSelected S, f (outsideVertex j) := by
  classical
  have hSum : (∑ v ∈ S, f v) = ∑ v, if v ∈ S then f v else 0 := by
    rw [← sum_filter]
    simp
  rw [hSum, sum_vertex]
  simp only [oldSelected, outsideSelected, sum_filter]

private theorem selected_card (S : Finset Vertex) :
    S.card = (if rootVertex ∈ S then 1 else 0) + (oldSelected S).card + (outsideSelected S).card := by
  simpa only [sum_const, smul_eq_mul, Nat.mul_one] using sum_selected S (fun _ => 1)

@[simp] private theorem oldSelected_compl (S : Finset Vertex) :
    oldSelected (univ \ S) = univ \ oldSelected S := by
  ext i
  simp [oldSelected]

@[simp] private theorem outsideSelected_compl (S : Finset Vertex) :
    outsideSelected (univ \ S) = univ \ outsideSelected S := by
  ext j
  simp [outsideSelected]

private def attachments (rows : Rows) (O : Finset Old) (j : Outside) : Nat :=
  (O.filter fun i => j ∈ rows i).card

private theorem cross_outside (rows : Rows) (S : Finset Vertex) (j : Outside) :
    (S ∩ neighbors outside rows (outsideVertex j)).card =
      outsideCross (outsideSelected S) j + attachments rows (oldSelected S) j := by
  have hOld : oldSelected (S ∩ neighbors outside rows (outsideVertex j)) =
      (oldSelected S).filter fun i => j ∈ rows i := by
    ext i
    simp [oldSelected, neighbors]
  have hOutside : outsideSelected (S ∩ neighbors outside rows (outsideVertex j)) =
      outsideSelected S ∩ outsideNeighbors j := by
    ext k
    simp [outsideSelected, neighbors, outsideNeighbors]
  have hRoot : rootVertex ∉ S ∩ neighbors outside rows (outsideVertex j) := by simp [neighbors]
  rw [selected_card, if_neg hRoot, Nat.zero_add, hOld, hOutside]
  exact Nat.add_comm _ _

private theorem cross_old (rows : Rows) (S : Finset Vertex) (i : Old) :
    (S ∩ neighbors outside rows (oldVertex i)).card =
      (if rootVertex ∈ S then 1 else 0) + (rows i ∩ outsideSelected S).card := by
  have hOld : oldSelected (S ∩ neighbors outside rows (oldVertex i)) = ∅ := by
    ext k
    simp [oldSelected, neighbors]
  have hOutside : outsideSelected (S ∩ neighbors outside rows (oldVertex i)) = rows i ∩ outsideSelected S := by
    ext j
    simp [outsideSelected, neighbors, and_comm]
  rw [selected_card, hOld, card_empty, Nat.add_zero, hOutside]
  simp [neighbors]

private theorem degree_outside (rows : Rows) (j : Outside) :
    (neighbors outside rows (outsideVertex j)).card = outsideDegree j + attachments rows univ j := by
  simpa [oldSelected, outsideSelected, outsideCross, outsideDegree] using
    cross_outside rows (univ : Finset Vertex) j

private theorem degree_old (rows : Rows) (i : Old) :
    (neighbors outside rows (oldVertex i)).card = 1 + (rows i).card := by
  simpa [outsideSelected] using cross_old rows (univ : Finset Vertex) i

private theorem attachment_cut (rows : Rows) (O : Finset Old) (U : Finset Outside) :
    (∑ i ∈ O, (rows i ∩ U).card) = ∑ j ∈ U, attachments rows O j := by
  let R := fun i j => j ∈ rows i
  calc
    _ = ∑ i ∈ O, (U.bipartiteAbove R i).card := by
      apply sum_congr rfl
      intro i _
      congr 1
      ext j
      simp [R, and_comm]
    _ = ∑ j ∈ U, (O.bipartiteBelow R j).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = _ := rfl

private def oldDef (rows : Rows) (O : Finset Old) : Nat := ∑ i ∈ O, spokeDeficit (1 + (rows i).card)

private def oldShort (rows : Rows) (O : Finset Old) (U : Finset Outside) : Nat :=
  ∑ i ∈ univ \ O, (2 - (rows i ∩ U).card)

private theorem global_cost_lower (rows : Rows) (S : Finset Vertex) (hRoot : rootVertex ∉ S) :
    oldDef rows (oldSelected S) +
      actualDef (outsideSelected S) (attachments rows univ) +
      actualShort (outsideSelected S) (attachments rows (oldSelected S)) +
      oldShort rows (oldSelected S) (outsideSelected S) ≤ cost outside rows false S := by
  let d := fun v : Vertex => spokeDeficit (neighbors outside rows v).card
  let s := fun v : Vertex => 2 - (S ∩ neighbors outside rows v).card
  have hD := sum_selected S d
  rw [if_neg hRoot, Nat.zero_add] at hD
  have hDOld : (∑ i ∈ oldSelected S, d (oldVertex i)) = oldDef rows (oldSelected S) := by
    simp only [d, oldDef, degree_old]
  have hDOutside : (∑ j ∈ outsideSelected S, d (outsideVertex j)) =
      actualDef (outsideSelected S) (attachments rows univ) := by
    simp only [d, actualDef, degree_outside]
  rw [hDOld, hDOutside] at hD
  have hS := sum_selected (univ \ S) s
  rw [oldSelected_compl, outsideSelected_compl] at hS
  have hSOld : (∑ i ∈ univ \ oldSelected S, s (oldVertex i)) =
      oldShort rows (oldSelected S) (outsideSelected S) := by
    simp only [s, oldShort, cross_old, if_neg hRoot, Nat.zero_add]
  have hSOutside : (∑ j ∈ univ \ outsideSelected S, s (outsideVertex j)) =
      actualShort (outsideSelected S) (attachments rows (oldSelected S)) := by
    simp only [s, actualShort, cross_outside]
  rw [hSOld, hSOutside] at hS
  have hCost : cost outside rows false S = (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, s v := by
    simp [cost, d, s]
  omega

private theorem old_complement_card (O : Finset Old) : (univ \ O).card = 5 - O.card := by
  have hPart := card_sdiff_add_card_inter (univ : Finset Old) O
  simp only [univ_inter, card_univ, Fintype.card_fin] at hPart
  omega

private theorem attachments_bound (rows : Rows) (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (O : Finset Old) (j : Outside) : attachments rows O j ≤ outsideCap j := by
  have h := hDegree (outsideVertex j)
  rw [degree_outside] at h
  have hSub : attachments rows O j ≤ attachments rows univ j := card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  unfold outsideCap
  omega

private theorem old_def_zero (rows : Rows) (O : Finset Old) (hZero : oldDef rows O = 0) :
    (∑ j, attachments rows O j) ≤ O.card := by
  rw [← attachment_cut rows O univ]
  simp only [inter_univ]
  have hRow (i : Old) (hi : i ∈ O) : (rows i).card ≤ 1 := by
    have hDef : spokeDeficit (1 + (rows i).card) ≤ oldDef rows O :=
      single_le_sum (f := fun j => spokeDeficit (1 + (rows j).card)) (fun _ _ => Nat.zero_le _) hi
    by_contra! hLarge
    have hThree : ¬ 1 + (rows i).card < 3 := by omega
    have hPos : 0 < spokeDeficit (1 + (rows i).card) := by
      unfold spokeDeficit
      rw [if_neg hThree]
      split <;> decide
    omega
  simpa using (sum_le_sum (s := O) hRow : (∑ i ∈ O, (rows i).card) ≤ ∑ _ ∈ O, 1)

private theorem global_cost_outside (rows : Rows) (S : Finset Vertex) :
    actualDef (outsideSelected S) (attachments rows univ) +
      actualShort (outsideSelected S) (attachments rows (oldSelected S)) ≤ cost outside rows false S := by
  let d := fun v : Vertex => spokeDeficit (neighbors outside rows v).card
  let s := fun v : Vertex => 2 - (S ∩ neighbors outside rows v).card
  have hD := sum_selected S d
  have hS := sum_selected (univ \ S) s
  rw [outsideSelected_compl] at hS
  simp only [d, degree_outside] at hD
  simp only [s, cross_outside] at hS
  have hCost : cost outside rows false S = (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, s v := by
    simp [cost, d, s]
  simp only [d, s] at hCost
  unfold actualDef actualShort
  omega

private theorem cross_same_side (U : Finset Outside) (hU : U ⊆ leftSide) {j : Outside}
    (hj : j ∈ leftSide) : outsideCross U j = 0 := by
  have hEmpty : U ∩ outsideNeighbors j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    have hAdj : outside.Adj j k := (mem_filter.mp (mem_inter.mp hk).2).2
    exact ((outside_adj_iff j k).mp hAdj).elim
      (fun h => h.2 (hU (mem_inter.mp hk).1)) (fun h => h.1 hj)
  simp [outsideCross, hEmpty]

private theorem cross_opposite_side (U : Finset Outside) (hU : U ⊆ leftSide) {j : Outside}
    (hj : j ∉ leftSide) : outsideCross U j = U.card := by
  have hSub : U ⊆ outsideNeighbors j := fun k hk =>
    mem_filter.mpr ⟨mem_univ _, (outside_adj_iff j k).mpr (Or.inr ⟨hj, hU hk⟩)⟩
  simp [outsideCross, inter_eq_left.mpr hSub]

private theorem row_sub_left (rows : Rows) (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (i : Old) : rows i ⊆ leftSide := by
  intro j hji
  by_contra hj
  have hCap := attachments_bound rows hDegree univ j
  simp only [outsideCap, outside_degree_table, if_neg hj, Nat.sub_self] at hCap
  have hAttach : 0 < attachments rows univ j :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hji⟩⟩
  omega

private theorem left_deficit (a : Nat) : spokeDeficit (3 + a) = 1 + if 0 < a then 1 else 0 := by
  cases a with
  | zero => decide
  | succ a =>
    simp [spokeDeficit, show ¬ 3 + (a + 1) < 4 by omega, show ¬ 3 + (a + 1) < 3 by omega]

private theorem right_deficit (a : Nat) : spokeDeficit (5 + a) = 2 := by
  simp [spokeDeficit, show ¬ 5 + a < 3 by omega, show ¬ 5 + a < 4 by omega]

private theorem actualDef_left (U : Finset Outside) (total : Outside → Nat) (hU : U ⊆ leftSide) :
    actualDef U total = U.card + (U.filter fun j => 0 < total j).card := by
  unfold actualDef
  calc
    _ = ∑ j ∈ U, (1 + if 0 < total j then 1 else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [outside_degree_table, if_pos (hU hj), left_deficit]
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp

private theorem left_remaining_card {U : Finset Outside} (hU : U ⊆ leftSide) :
    (leftSide \ U).card + U.card = 5 := by
  simpa only [inter_eq_right.mpr hU, left_card] using card_sdiff_add_card_inter leftSide U

private theorem outside_short_bound {U : Finset Outside} (hU : U ⊆ leftSide) (chosen : Outside → Nat) :
    2 * (5 - U.card) ≤ actualShort U chosen + ∑ j ∈ leftSide \ U, chosen j := by
  have hCard := left_remaining_card hU
  have hLeft : (∑ j ∈ leftSide \ U, (2 - chosen j)) ≤ actualShort U chosen := by
    unfold actualShort
    calc
      _ = ∑ j ∈ leftSide \ U, (2 - (outsideCross U j + chosen j)) := by
        apply sum_congr rfl
        intro j hj
        rw [cross_same_side U hU (mem_sdiff.mp hj).1, Nat.zero_add]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2⟩) (fun _ _ _ => Nat.zero_le _)
  have hBoth : 2 * (leftSide \ U).card ≤
      (∑ j ∈ leftSide \ U, (2 - chosen j)) + ∑ j ∈ leftSide \ U, chosen j := by
    rw [← sum_add_distrib]
    simpa [Nat.mul_comm] using sum_le_sum (s := leftSide \ U)
      (fun j _ => show 2 ≤ (2 - chosen j) + chosen j by omega)
  omega

private theorem uses_left (rows : Rows) (S : Finset Vertex)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hIndependent : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j)
    (hCost : cost outside rows false S ≤ 4) :
    outsideSelected S ⊆ leftSide := by
  let U := outsideSelected S
  let O := oldSelected S
  intro j hj
  by_contra hjLeft
  have hU : U ⊆ rightSide := by
    intro k hk
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, fun hkLeft => ?_⟩
    exact hIndependent _ (mem_filter.mp hk).2 _ (mem_filter.mp hj).2
      ((adj_outside_outside rows k j).mpr ((outside_adj_iff k j).mpr (Or.inl ⟨hkLeft, hjLeft⟩)))
  let V := rightSide \ U
  have hCard : V.card + U.card = 3 := by
    simpa only [V, inter_eq_right.mpr hU, right_card] using card_sdiff_add_card_inter rightSide U
  have hDef : actualDef U (attachments rows univ) = 2 * U.card := by
    unfold actualDef
    calc
      _ = ∑ k ∈ U, (2 : Nat) := by
        apply sum_congr rfl
        intro k hk
        rw [outside_degree_table, if_neg (mem_sdiff.mp (hU hk)).2, right_deficit]
      _ = _ := by simp [Nat.mul_comm]
  have hShort : 2 * V.card ≤ actualShort U (attachments rows O) := by
    have hPoint (k : Outside) (hk : k ∈ V) : outsideCross U k + attachments rows O k = 0 := by
      have hkLeft := (mem_sdiff.mp (mem_sdiff.mp hk).1).2
      have hCross : outsideCross U k = 0 := by
        have hEmpty : U ∩ outsideNeighbors k = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          have hpLeft := (mem_sdiff.mp (hU (mem_inter.mp hp).1)).2
          have hAdj := (mem_filter.mp (mem_inter.mp hp).2).2
          exact ((outside_adj_iff k p).mp hAdj).elim (fun h => hkLeft h.1) (fun h => hpLeft h.2)
        simp [outsideCross, hEmpty]
      have hBound := attachments_bound rows hDegree O k
      simp only [outsideCap, outside_degree_table, if_neg hkLeft, Nat.sub_self] at hBound
      omega
    unfold actualShort
    calc
      _ = ∑ k ∈ V, (2 : Nat) := by simp [Nat.mul_comm]
      _ = ∑ k ∈ V, (2 - (outsideCross U k + attachments rows O k)) := by
        apply sum_congr rfl
        intro k hk
        rw [hPoint k hk, Nat.sub_zero]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hk).2⟩) (fun _ _ _ => Nat.zero_le _)
  have hBudget := global_cost_outside rows S
  change actualDef U (attachments rows univ) + actualShort U (attachments rows O) ≤ _ at hBudget
  omega

private theorem all_old_selected (rows : Rows) (S : Finset Vertex)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j)
    (hWidth : 6 ≤ S.card) (hCost : cost outside rows false S ≤ 4) :
    rootVertex ∉ S ∧ oldSelected S = univ ∧ outsideSelected S ⊆ leftSide := by
  let U := outsideSelected S
  let O := oldSelected S
  have hU : U ⊆ leftSide := uses_left rows S hDegree hInd hCost
  have hUCard : U.card ≤ 5 := (card_le_card hU).trans left_card.le
  have hDef := actualDef_left U (attachments rows univ) hU
  have hSplit : S.card = (if rootVertex ∈ S then 1 else 0) + O.card + U.card := selected_card S
  have hRoot : rootVertex ∉ S := by
    intro hr
    have hOEmpty : O = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hInd _ hr _ (mem_filter.mp hi).2 (adj_root_old rows i)
    rw [hOEmpty, card_empty, if_pos hr] at hSplit
    have hBudget := global_cost_outside rows S
    change actualDef U (attachments rows univ) + actualShort U (attachments rows O) ≤ _ at hBudget
    omega
  rw [if_neg hRoot, Nat.zero_add] at hSplit
  refine ⟨hRoot, ?_, hU⟩
  by_contra hO
  have hOCard : O.card < 5 := by
    have hLe : O.card ≤ 5 := by simpa using card_le_univ O
    have hNe : O.card ≠ 5 := fun h => hO (O.eq_univ_of_card (by simpa using h))
    omega
  let T := U.filter fun j => 0 < attachments rows univ j
  change actualDef U (attachments rows univ) = U.card + T.card at hDef
  have hOldShort : 2 - T.card ≤ oldShort rows O U := by
    have hMissing : (univ \ O).Nonempty := by
      apply card_pos.mp
      rw [old_complement_card]
      omega
    obtain ⟨i, hi⟩ := hMissing
    have hRows : (rows i ∩ U).card ≤ T.card := by
      apply card_le_card
      intro j hj
      obtain ⟨hr, hChoice⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨hChoice, card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hr⟩⟩⟩
    exact (show 2 - T.card ≤ 2 - (rows i ∩ U).card by omega).trans
      (single_le_sum (f := fun i => 2 - (rows i ∩ U).card) (fun _ _ => Nat.zero_le _) hi)
  have hBudget := global_cost_lower rows S hRoot
  change oldDef rows O + actualDef U (attachments rows univ) +
    actualShort U (attachments rows O) + oldShort rows O U ≤ _ at hBudget
  have hSmall : U.card = 2 ∧ O.card = 4 := by omega
  have hZero : oldDef rows O = 0 := by omega
  have hShortZero : actualShort U (attachments rows O) = 0 := by omega
  have hTotal := old_def_zero rows O hZero
  have hBound := outside_short_bound hU (attachments rows O)
  have hSub : (∑ j ∈ leftSide \ U, attachments rows O j) ≤ ∑ j, attachments rows O j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

/-- In every global witness the five old vertices are selected and the selected
outside vertices are on the degree-three side with no old attachments. -/
theorem global_support_structure {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses outside rows selected rank) :
    rootVertex ∉ selected false ∧ oldSelected (selected false) = univ ∧
      outsideSelected (selected false) ⊆ leftSide ∧
      ∀ j ∈ outsideSelected (selected false), ∀ i, j ∉ rows i := by
  obtain ⟨hRoot, hOld, hSide⟩ := all_old_selected rows (selected false) h.degree
    (h.independent false) h.globalLower h.globalCost
  refine ⟨hRoot, hOld, hSide, fun j hj i hji => ?_⟩
  have hi : i ∈ oldSelected (selected false) := by rw [hOld]; exact mem_univ _
  exact h.independent false _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
    ((adj_old_outside rows i j).mpr hji)

private theorem outside_short_exact (rows : Rows) (U : Finset Outside) (hU : U ⊆ leftSide)
    (O : Finset Old) (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5) :
    actualShort U (attachments rows O) =
      (∑ j ∈ leftSide \ U, (2 - attachments rows O j)) + 3 * (2 - U.card) := by
  have hPartition : univ \ U = (leftSide \ U) ∪ rightSide := by
    ext j
    simp only [mem_sdiff, mem_univ, true_and, mem_union, rightSide]
    by_cases hj : j ∈ leftSide
    · simp [hj]
    · have hju : j ∉ U := fun h => hj (hU h)
      simp [hj, hju]
  have hDisj : Disjoint (leftSide \ U) rightSide := Finset.disjoint_left.mpr fun _ hj hRight =>
    (mem_sdiff.mp hRight).2 (mem_sdiff.mp hj).1
  unfold actualShort
  rw [hPartition, sum_union hDisj]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [cross_same_side U hU (mem_sdiff.mp hj).1, Nat.zero_add]
  · calc
      _ = ∑ j ∈ rightSide, (2 - U.card) := by
        apply sum_congr rfl
        intro j hj
        have hjLeft := (mem_sdiff.mp hj).2
        have hCap := attachments_bound rows hDegree O j
        simp only [outsideCap, outside_degree_table, if_neg hjLeft, Nat.sub_self] at hCap
        rw [cross_opposite_side U hU hjLeft, Nat.eq_zero_of_le_zero hCap, Nat.add_zero]
      _ = _ := by rw [sum_const, smul_eq_mul, right_card]

private theorem row_deficit_nonempty (k : Nat) (hk : k ≤ 3) :
    k = spokeDeficit (1 + k) + if 0 < k then 1 else 0 := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Only one to three degree-three outside columns can have attachments.
Their capacities are two, and the number of nonempty old rows is at least
one greater than the number of available columns. -/
private theorem global_mask_structure_selected {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses outside rows selected rank) :
    let U := outsideSelected (selected false)
    U ⊆ leftSide ∧ 2 ≤ U.card ∧ U.card ≤ 4 ∧
      (∀ i, rows i ⊆ leftSide \ U) ∧
      (∀ j, (univ.filter fun i : Old => j ∈ rows i).card ≤ 2) ∧
      6 - U.card ≤ (univ.filter fun i => (rows i).Nonempty).card := by
  let S := selected false
  let U := outsideSelected S
  let Q := leftSide \ U
  obtain ⟨hRoot, hOld, hU, hNoAttach⟩ := global_support_structure h
  change U ⊆ leftSide at hU
  have hQCard : Q.card + U.card = 5 := left_remaining_card hU
  have hRow (i : Old) : rows i ⊆ Q := fun j hj =>
    mem_sdiff.mpr ⟨row_sub_left rows h.degree i hj, fun hu => hNoAttach j hu i hj⟩
  have hUPos : 1 ≤ U.card := by
    have hSplit := selected_card S
    change S.card = (if rootVertex ∈ S then 1 else 0) + (oldSelected S).card + U.card at hSplit
    rw [if_neg hRoot, Nat.zero_add, hOld, card_univ, Fintype.card_fin] at hSplit
    have hWidth : 6 ≤ S.card := h.globalLower
    omega
  have hDef : actualDef U (attachments rows univ) = U.card := by
    have hClip := actualDef_left U (attachments rows univ) hU
    have hEmpty : (U.filter fun j => 0 < attachments rows univ j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hjU, hjPos⟩ := mem_filter.mp hj
      obtain ⟨i, hi⟩ := card_pos.mp hjPos
      exact hNoAttach _ hjU _ (mem_filter.mp hi).2
    simpa only [hEmpty, card_empty, Nat.add_zero] using hClip
  have hCut : (∑ i : Old, (rows i).card) = ∑ j ∈ Q, attachments rows univ j := by
    rw [← attachment_cut rows univ Q]
    exact sum_congr rfl (fun i _ => congrArg card (inter_eq_left.mpr (hRow i)).symm)
  have hBudget := global_cost_lower rows S hRoot
  change oldDef rows (oldSelected S) + actualDef U (attachments rows univ) +
    actualShort U (attachments rows (oldSelected S)) + oldShort rows (oldSelected S) U ≤ _ at hBudget
  rw [hOld, hDef, outside_short_exact rows U hU univ h.degree] at hBudget
  change oldDef rows univ + U.card +
    ((∑ j ∈ Q, (2 - attachments rows univ j)) + 3 * (2 - U.card)) +
    oldShort rows univ U ≤ _ at hBudget
  have hCost : cost outside rows false S ≤ 4 := h.globalCost
  have hLeftShort : 2 * Q.card ≤ (∑ j ∈ Q, (2 - attachments rows univ j)) +
      ∑ j ∈ Q, attachments rows univ j := by
    rw [← sum_add_distrib]
    simpa [Nat.mul_comm] using sum_le_sum (s := Q)
      (fun j _ => show 2 ≤ (2 - attachments rows univ j) + attachments rows univ j by omega)
  have hTwo : 2 ≤ U.card := by
    by_contra! hNot
    have hOne : U.card = 1 := by omega
    simp only [hOne, Nat.reduceSub, Nat.reduceMul] at hBudget
    have hd : oldDef rows univ = 0 := by omega
    have hTotal := old_def_zero rows univ hd
    rw [card_univ, Fintype.card_fin] at hTotal
    have hSub : (∑ j ∈ Q, attachments rows univ j) ≤ ∑ j, attachments rows univ j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  have hFour : U.card ≤ 4 := by omega
  have hAttach (j : Outside) : attachments rows univ j ≤ 2 := by
    have hCap := attachments_bound rows h.degree univ j
    unfold outsideCap at hCap
    rw [outside_degree_table] at hCap
    split at hCap <;> omega
  have hSum : (∑ i : Old, (rows i).card) = oldDef rows univ +
      (univ.filter fun i => (rows i).Nonempty).card := by
    calc
      _ = ∑ i : Old, (spokeDeficit (1 + (rows i).card) + if 0 < (rows i).card then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        exact row_deficit_nonempty _ ((card_le_card (hRow i)).trans (by omega))
      _ = _ := by
        simp only [oldDef, sum_add_distrib, ← card_pos, ← sum_filter]
        simp
  refine ⟨hU, hTwo, hFour, hRow, hAttach, ?_⟩
  change 6 - U.card ≤ (univ.filter fun i => (rows i).Nonempty).card
  omega

theorem global_mask_structure {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses outside rows selected rank) :
    ∃ U : Finset Outside, U ⊆ leftSide ∧ 2 ≤ U.card ∧ U.card ≤ 4 ∧
      (∀ i, rows i ⊆ leftSide \ U) ∧
      (∀ j, (univ.filter fun i : Old => j ∈ rows i).card ≤ 2) ∧
      6 - U.card ≤ (univ.filter fun i => (rows i).Nonempty).card :=
  ⟨outsideSelected (selected false), global_mask_structure_selected h⟩

private theorem selected_outside_side (rows : Rows) (S : Finset Vertex)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) :
    outsideSelected S ⊆ leftSide ∨ outsideSelected S ⊆ rightSide := by
  by_cases h : outsideSelected S ⊆ leftSide
  · exact Or.inl h
  · refine Or.inr fun j hj => mem_sdiff.mpr ⟨mem_univ _, fun hjL => ?_⟩
    apply h
    intro k hk
    by_contra hkL
    exact hInd _ (mem_filter.mp hj).2 _ (mem_filter.mp hk).2
      ((adj_outside_outside rows j k).mpr ((outside_adj_iff j k).mpr (Or.inl ⟨hjL, hkL⟩)))

private theorem cross_root (rows : Rows) (S : Finset Vertex) :
    (S ∩ neighbors outside rows rootVertex).card = (oldSelected S).card := by
  have hOld : oldSelected (S ∩ neighbors outside rows rootVertex) = oldSelected S := by
    ext i
    simp [oldSelected, neighbors]
  have hOutside : outsideSelected (S ∩ neighbors outside rows rootVertex) = ∅ := by
    ext j
    have hMiss : ¬ (graph outside rows).Adj rootVertex (outsideVertex j) :=
      fun h => not_adj_outside_root rows j h.symm
    simp [outsideSelected, neighbors, hMiss]
  have hRoot : rootVertex ∉ S ∩ neighbors outside rows rootVertex := by simp [neighbors]
  rw [selected_card, if_neg hRoot, hOld, hOutside, card_empty]
  simp

private theorem local_grade_sum {rows : Rows} {spokes : Vertex → Nat}
    (bounds : Bounds outside rows spokes) (Q : Finset Outside) (hQ : Q.card ≤ 3)
    (hRows : ∀ i, rows i ⊆ Q) (S : Finset Vertex) (hRoot : rootVertex ∉ S)
    (hSide : outsideSelected S ⊆ leftSide ∨ outsideSelected S ⊆ rightSide) :
    (∑ v ∈ S, (degreeSixLabel outside rows spokes).grade v) ≤ 9 * S.card + 3 := by
  let g := (degreeSixLabel outside rows spokes).grade
  let O := oldSelected S
  let U := outsideSelected S
  have hOldSum : (∑ i ∈ O, g (oldVertex i)) ≤ 9 * O.card := by
    calc
      _ ≤ ∑ _ ∈ O, (9 : Nat) := by
        refine sum_le_sum fun i _ => ?_
        have hRow : (rows i).card ≤ 3 := (card_le_card (hRows i)).trans hQ
        have hc := bounds.spokes_le_cap outside (oldVertex i)
        rw [degree_old] at hc
        change (degreeSixLabel outside rows spokes).grade (oldVertex i) ≤ 9
        rw [degreeSixLabel_grade, degree_old]
        unfold zeroMarkDegreeFiveSpokeCap at hc
        split at hc <;> (try split at hc) <;> omega
      _ = _ := by simp [Nat.mul_comm]
  have hOutsideSum : (∑ j ∈ U, g (outsideVertex j)) ≤ 9 * U.card + 3 := by
    rcases hSide with hU | hU
    · have hAtMost : (U.filter fun j => j ∈ Q).card ≤ 3 :=
        (card_le_card fun _ hj => (mem_filter.mp hj).2).trans hQ
      calc
        _ ≤ ∑ j ∈ U, (9 + if j ∈ Q then 1 else 0) := by
          apply sum_le_sum
          intro j hj
          by_cases hJ : j ∈ Q
          · rw [if_pos hJ]
            exact bounds.grade (outsideVertex j)
          · rw [if_neg hJ, Nat.add_zero]
            have hNone : attachments rows univ j = 0 := by
              apply card_eq_zero.mpr
              exact eq_empty_iff_forall_notMem.mpr fun i hi => hJ (hRows i (mem_filter.mp hi).2)
            have hDegree : (neighbors outside rows (outsideVertex j)).card = 3 := by
              rw [degree_outside, outside_degree_table, if_pos (hU hj), hNone, Nat.add_zero]
            have hCap := bounds.spokes_le_cap outside (outsideVertex j)
            rw [hDegree] at hCap
            change (degreeSixLabel outside rows spokes).grade (outsideVertex j) ≤ 9
            rw [degreeSixLabel_grade, hDegree]
            have : zeroMarkDegreeFiveSpokeCap 3 = 6 := by decide
            omega
        _ = 9 * U.card + (U.filter fun j => j ∈ Q).card := by
          rw [sum_add_distrib, ← sum_filter]
          simp [Nat.mul_comm]
        _ ≤ _ := Nat.add_le_add_left hAtMost _
    · have hSize : U.card ≤ 3 := (card_le_card hU).trans right_card.le
      have hSumBound : (∑ j ∈ U, g (outsideVertex j)) ≤ 10 * U.card := by
        simpa [Nat.mul_comm] using
          (sum_le_sum (s := U) (fun j _ => bounds.grade (outsideVertex j)) :
            (∑ j ∈ U, g (outsideVertex j)) ≤ ∑ _ ∈ U, 10)
      omega
  have hSplit := sum_selected S g
  rw [if_neg hRoot, Nat.zero_add] at hSplit
  have hCard := selected_card S
  rw [if_neg hRoot, Nat.zero_add] at hCard
  change (∑ v ∈ S, g v) = (∑ i ∈ O, g (oldVertex i)) + ∑ j ∈ U, g (outsideVertex j) at hSplit
  change S.card = O.card + U.card at hCard
  change (∑ v ∈ S, g v) ≤ _
  omega

private theorem local_excess_lower {rows : Rows} {spokes : Vertex → Nat} (x : Old) (S : Finset Vertex)
    (hU : outsideSelected S ⊆ leftSide) :
    3 * ((outsideSelected S).card - 2) + (if rootVertex ∈ S then 0 else (oldSelected S).card - 2) ≤
      (degreeSixLabel outside rows spokes).excess (oldVertex x) S := by
  let U := outsideSelected S
  let D := (univ \ S).erase (oldVertex x)
  let e := fun v => (S ∩ neighbors outside rows v).card - 2
  have hE : (degreeSixLabel outside rows spokes).excess (oldVertex x) S = ∑ v ∈ D, e v := by
    simp only [DegreeSixLabel.excess, DegreeSixLabel.crossings, degreeSixLabel_neighbors, D, e,
      inter_comm]
  have hD : outsideSelected D = univ \ U := by
    ext j
    simp [outsideSelected, D, U]
  have hRight : rightSide ⊆ univ \ U := fun j hj =>
    mem_sdiff.mpr ⟨mem_univ _, fun hju => (mem_sdiff.mp hj).2 (hU hju)⟩
  have hOutsideSum : 3 * (U.card - 2) ≤ ∑ j ∈ outsideSelected D, e (outsideVertex j) := by
    rw [hD]
    calc
      _ = ∑ _ ∈ rightSide, (U.card - 2) := by rw [sum_const, smul_eq_mul, right_card]
      _ ≤ ∑ j ∈ rightSide, e (outsideVertex j) := by
        refine sum_le_sum fun j hj => ?_
        dsimp [e]
        rw [cross_outside, cross_opposite_side U hU (mem_sdiff.mp hj).2]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hRight (fun _ _ _ => Nat.zero_le _)
  have hRNe : rootVertex ≠ oldVertex x := by simp [rootVertex, oldVertex]
  have hRootSum : (if rootVertex ∈ D then e rootVertex else 0) =
      if rootVertex ∈ S then 0 else (oldSelected S).card - 2 := by
    by_cases hr : rootVertex ∈ S <;> simp [D, hRNe, e, hr, cross_root]
  rw [hE, sum_selected, hRootSum]
  change 3 * (U.card - 2) + (if rootVertex ∈ S then 0 else (oldSelected S).card - 2) ≤ _
  omega

private theorem no_singleton_row {rows : Rows} {spokes : Vertex → Nat} {x : Old}
    (bounds : Bounds outside rows spokes) (Q : Finset Outside) (hQ : Q ⊆ leftSide) (hQCard : Q.card ≤ 3)
    (hRows : ∀ i, rows i ⊆ Q) (hSingle : (rows x).card = 1)
    {m : Nat} {S : Finset Vertex}
    (h : DegreeSixRowCandidate (degreeSixLabel outside rows spokes) (oldVertex x) m S) :
    False := by
  let L := degreeSixLabel outside rows spokes
  let O := oldSelected S
  let U := outsideSelected S
  let r : Bool := decide (rootVertex ∈ S)
  let l : Bool := decide (U ⊆ leftSide)
  let p := L.crossings (oldVertex x) S
  have hInd (i : Vertex) (hi : i ∈ S) (j : Vertex) (hj : j ∈ S) : ¬ (graph outside rows).Adj i j :=
    fun hAdj => h.independent i hi j hj
      (by rw [degreeSixLabel_neighbors]; exact mem_filter.mpr ⟨mem_univ _, hAdj⟩)
  have hSide := selected_outside_side rows S hInd
  have hCount : S.card = (if r then 1 else 0) + O.card + U.card := by
    simpa only [r, decide_eq_true_eq] using selected_card S
  have hP : p = (if r then 1 else 0) + (rows x ∩ U).card := by
    simpa only [p, L, r, DegreeSixLabel.crossings, degreeSixLabel_neighbors, decide_eq_true_eq,
      inter_comm] using cross_old rows S x
  have hPBound : p ≤ (if r then 1 else 0) + 1 := by
    have hCard : (rows x ∩ U).card ≤ 1 := (card_le_card inter_subset_left).trans hSingle.le
    omega
  have hOld : O.card ≤ 4 := by
    have hNe : O ≠ univ := by
      intro heq
      have hxO : x ∈ O := heq.symm ▸ mem_univ x
      exact h.center_omitted ((mem_filter.mp hxO).2)
    have hc : O.card ≤ 5 := by simpa using card_le_univ O
    have hCardNe : O.card ≠ 5 := fun heq => hNe (O.eq_univ_of_card (by simpa using heq))
    omega
  have hDisjoint : r = true → O.card = 0 := by
    intro hr
    have hRoot : rootVertex ∈ S := of_decide_eq_true hr
    have hEmpty : O = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      hInd _ hRoot _ (mem_filter.mp hi).2 (adj_root_old rows i)
    simp [hEmpty]
  have hOut : U.card ≤ 5 := by
    rcases hSide with hLeft | hRight
    · exact (card_le_card hLeft).trans left_card.le
    · exact (card_le_card hRight).trans (right_card.le.trans (by decide))
  have hHeld : (if r then 1 else 0) < p → l = true := by
    intro hp
    have hCross : 0 < (rows x ∩ U).card := by omega
    obtain ⟨j, hj⟩ := card_pos.mp hCross
    have hjLeft := hQ (hRows x (mem_inter.mp hj).1)
    rcases hSide with hLeft | hRight
    · exact decide_eq_true hLeft
    · exact False.elim ((mem_sdiff.mp (hRight (mem_inter.mp hj).2)).2 hjLeft)
  have hLarge : 3 < U.card → l = true := by
    intro hu
    rcases hSide with hLeft | hRight
    · exact decide_eq_true hLeft
    · exact False.elim (Nat.not_le_of_gt hu ((card_le_card hRight).trans right_card.le))
  have hE : l = true → 3 * (U.card - 2) + (if r then 0 else O.card - 2) ≤ L.excess (oldVertex x) S := by
    intro hl
    simpa only [r, decide_eq_true_eq] using
      (local_excess_lower (spokes := spokes) x S (of_decide_eq_true hl))
  have hGrade : (∑ v ∈ S, L.grade v) ≤ 10 * S.card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := S) (fun v _ => bounds.grade v) :
        (∑ v ∈ S, L.grade v) ≤ ∑ _ ∈ S, 10)
  have hGradeNoRoot : r = false → (∑ v ∈ S, L.grade v) ≤ 9 * S.card + 3 := fun hr =>
    local_grade_sum bounds Q hQCard hRows S (of_decide_eq_false hr) hSide
  exact (not_lt_of_ge h.raw)
    (singleton_terminal_arithmetic m S.card p O.card U.card (L.excess (oldVertex x) S)
      (∑ v ∈ S, L.grade v) r l h.moves hPBound h.width hCount hOld hDisjoint hOut hHeld hLarge hE
      hGrade hGradeNoRoot)

private theorem global_actual_budget {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) :
    let S := highLabels e K
    (∑ v ∈ S, (7 - spokes v)) + ∑ v ∈ univ \ S, (2 - (S ∩ neighbors outside rows v).card) ≤ 4 := by
  let L := degreeSixLabel outside rows spokes
  let S := highLabels e K
  let C := fun j => (S ∩ neighbors outside rows j).card
  let O := (univ : Finset Vertex) \ S
  obtain ⟨hIndS, hWidth, hRaw⟩ :=
    degreeSix_global_cap_raw_budget h hInd hLocal hSize L.grade (fun _ => le_rfl)
  change (∑ v ∈ S, (7 - spokes v)) + ∑ v ∈ O, (2 - C v) ≤ 4
  have hSymm (i j : Vertex) : j ∈ neighbors outside rows i ↔ i ∈ neighbors outside rows j := by
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact ⟨fun ha => ha.symm, fun ha => ha.symm⟩
  have hCut : (∑ v ∈ S, (neighbors outside rows v).card) = ∑ v ∈ O, C v :=
    zero_mark_global_high_cut (neighbors outside rows) S hSymm
      (by simpa only [degreeSixLabel_neighbors] using hIndS)
  have hSums : (∑ v ∈ S, L.grade v) + (∑ v ∈ S, (7 - spokes v)) =
      (∑ v ∈ S, (neighbors outside rows v).card) + 7 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ v ∈ S, ((neighbors outside rows v).card + 7) := by
        apply sum_congr rfl
        intro v _
        change (degreeSixLabel outside rows spokes).grade v + (7 - spokes v) = _
        rw [degreeSixLabel_grade]
        have hv := bounds.zeroMark v
        omega
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have hCharge : (∑ v ∈ O, C v) + (∑ v ∈ O, (2 - C v)) =
      2 * O.card + ∑ v ∈ O, (C v - 2) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ v ∈ O, (2 + (C v - 2)) := sum_congr rfl (fun _ _ => by omega)
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have hCount : O.card + S.card = 14 := by
    simpa only [O, univ_inter, card_univ, Fintype.card_fin] using
      card_sdiff_add_card_inter (univ : Finset Vertex) S
  have hRaw' : 84 + (∑ v ∈ O, (C v - 2)) ≤ 5 * (12 - S.card) + ∑ v ∈ S, L.grade v := by
    simpa only [O, C, degreeSixLabel_neighbors] using hRaw
  change S.card ≤ 12 at hWidth
  omega

private theorem sorted_ambient_impossible {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hSorted : Monotone (rootMaskCode ∘ rows)) (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False := by
  let L := degreeSixLabel outside rows spokes
  let S := highLabels e K
  let U := outsideSelected S
  let Q := leftSide \ U
  obtain ⟨T, _, hw⟩ := RootCoverageAmbient.ambient_witnesses outside h bounds hSorted hRoot hInd hLocal hSize
  obtain ⟨hRootOmit, hOld, _, hUnattached⟩ := global_support_structure hw
  obtain ⟨hU, hTwo, _, hRow, hColumn, _⟩ := global_mask_structure_selected hw
  change rootVertex ∉ S at hRootOmit
  change oldSelected S = univ at hOld
  change U ⊆ leftSide at hU
  change 2 ≤ U.card at hTwo
  have hQCard : Q.card + U.card = 5 := left_remaining_card hU
  have hQSub : Q ⊆ leftSide := sdiff_subset
  have hRows (i : Old) : rows i ⊆ Q := hRow i
  have hSingleton (i : Old) (hi : (rows i).card = 1) : spokes (oldVertex i) ≤ 6 := by
    have hd : (L.neighbors (oldVertex i)).card = 2 := by
      change ((degreeSixLabel outside rows spokes).neighbors (oldVertex i)).card = 2
      rw [degreeSixLabel_neighbors, degree_old, hi]
    by_contra! hSpokes
    have hSeven := bounds.zeroMark (oldVertex i)
    have hGrade : L.grade (oldVertex i) = 9 := by
      change (L.neighbors (oldVertex i)).card + spokes (oldVertex i) = 9
      omega
    obtain ⟨_, _, _, _, _, hCandidate⟩ :=
      degreeSix_exists_terminal h (oldVertex i) hGrade hd (fun j => (bounds.zeroMark j).trans (by decide))
    exact no_singleton_row bounds Q hQSub (by omega) hRows hi hCandidate
  let d := fun v : Vertex => 7 - spokes v
  let s := fun v : Vertex => 2 - (S ∩ neighbors outside rows v).card
  let A := ∑ i : Old, (rows i).card
  let N := (univ.filter fun i : Old => 2 ≤ (rows i).card).card
  let D := ∑ i : Old, d (oldVertex i)
  let F := ∑ j ∈ Q, (2 - attachments rows univ j)
  have hOldBudget : A ≤ D + N := by
    change (∑ i : Old, (rows i).card) ≤ (∑ i : Old, d (oldVertex i)) +
      (univ.filter fun i : Old => 2 ≤ (rows i).card).card
    calc
      _ ≤ ∑ i : Old, (d (oldVertex i) + if 2 ≤ (rows i).card then 1 else 0) := by
        refine sum_le_sum fun i _ => ?_
        have hCap := bounds.spokes_le_cap outside (oldVertex i)
        rw [degree_old] at hCap
        have hMax := (card_le_card (hRows i)).trans (show Q.card ≤ 3 by omega)
        have hWidth : (rows i).card = 0 ∨ (rows i).card = 1 ∨ (rows i).card = 2 ∨ (rows i).card = 3 := by
          omega
        rcases hWidth with hi | hi | hi | hi
        · simp [hi]
        · have := hSingleton i hi
          simp [hi, d]
          omega
        · simp [hi, zeroMarkDegreeFiveSpokeCap] at hCap
          simp [hi, d]
          omega
        · simp [hi, zeroMarkDegreeFiveSpokeCap] at hCap
          simp [hi, d]
          omega
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp
  have hNLarge : 2 * N ≤ A := by
    change 2 * (univ.filter fun i : Old => 2 ≤ (rows i).card).card ≤ _
    calc
      _ = ∑ _ ∈ (univ.filter fun i : Old => 2 ≤ (rows i).card), (2 : Nat) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ (univ.filter fun i : Old => 2 ≤ (rows i).card), (rows i).card :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hCut : A = ∑ j ∈ Q, attachments rows univ j := by
    unfold A
    rw [← attachment_cut rows univ Q]
    exact sum_congr rfl (fun i _ => congrArg card (inter_eq_left.mpr (hRows i)).symm)
  have hCutCharge : A + F = 2 * Q.card := by
    rw [hCut]
    unfold F
    rw [← sum_add_distrib]
    calc
      _ = ∑ j ∈ Q, (2 : Nat) := by
        apply sum_congr rfl
        intro j _
        have hc : attachments rows univ j ≤ 2 := hColumn j
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hOutsideD : U.card ≤ ∑ j ∈ U, d (outsideVertex j) := by
    calc
      _ = ∑ _ ∈ U, (1 : Nat) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        have hZero : attachments rows univ j = 0 := by
          apply card_eq_zero.mpr
          exact eq_empty_iff_forall_notMem.mpr fun i hi => hUnattached j hj i (mem_filter.mp hi).2
        have hCap := bounds.spokes_le_cap outside (outsideVertex j)
        rw [degree_outside, outside_degree_table, if_pos (hU hj), hZero, Nat.add_zero] at hCap
        have hc : zeroMarkDegreeFiveSpokeCap 3 = 6 := by decide
        change 1 ≤ 7 - spokes (outsideVertex j)
        omega
  have hDef : D + U.card ≤ ∑ v ∈ S, d v := by
    rw [sum_selected, if_neg hRootOmit, Nat.zero_add, hOld]
    exact Nat.add_le_add_left hOutsideD D
  have hShort : F ≤ ∑ v ∈ univ \ S, s v := by
    have hOutside : F ≤ ∑ j ∈ univ \ U, s (outsideVertex j) := by
      unfold F
      calc
        _ = ∑ j ∈ Q, s (outsideVertex j) := by
          apply sum_congr rfl
          intro j hj
          dsimp [s]
          rw [cross_outside, hOld, cross_same_side U hU (mem_sdiff.mp hj).1, Nat.zero_add]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2⟩) (fun _ _ _ => Nat.zero_le _)
    rw [sum_selected, outsideSelected_compl]
    change F ≤ (if rootVertex ∈ univ \ S then s rootVertex else 0) +
      (∑ i ∈ oldSelected (univ \ S), s (oldVertex i)) + ∑ j ∈ univ \ U, s (outsideVertex j)
    omega
  have hActual : (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, s v ≤ 4 :=
    global_actual_budget h bounds hInd hLocal hSize
  omega

/-- A rooted high graph with the complete bipartite outside topology 409
is excluded directly by local bare-nine cuts and the actual global XII budget. -/
theorem no_ambient_of_outside_iso {B : SimpleGraph Outside} [DecidableRel B.Adj]
    {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (iso : B ≃g outside)
    (h : DegreeSixAmbient G e (degreeSixLabel B rows spokes)) (bounds : Bounds B rows spokes)
    (hRoot : (degreeSixLabel B rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False := by
  obtain ⟨_, _, _, hSorted, hAmbient, hBounds, _, hRoot'⟩ :=
    RootCoverageAmbient.ambient_to_sorted outside iso h bounds hRoot
  exact sorted_ambient_impossible hAmbient hBounds hSorted hRoot' hInd hLocal hSize

theorem no_ambient {n : Nat} {G : SimpleGraph (Fin n)} {e : Vertex ↪ Fin n}
    {rows : Rows} {spokes : Vertex → Nat} {K : Finset (Fin n)}
    (h : DegreeSixAmbient G e (degreeSixLabel outside rows spokes)) (bounds : Bounds outside rows spokes)
    (hRoot : (degreeSixLabel outside rows spokes).grade 13 = 10)
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12) : False :=
  no_ambient_of_outside_iso SimpleGraph.Iso.refl h bounds hRoot hInd hLocal hSize

end Erdos151.Order67.RootCoverageGroup409
