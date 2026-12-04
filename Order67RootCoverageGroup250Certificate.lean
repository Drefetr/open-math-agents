import Order67RootCoverageGroup250
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! A small global-support reduction for topology 250. -/

namespace Erdos151.Order67.RootCoverageGroup250

open Finset SimpleGraph
open scoped BigOperators

def A : Finset Outside := {2, 3, 4}
def B : Finset Outside := {5, 6, 7}

private def lowPair : Finset Outside := {0, 1}

private def outsideNeighbors (j : Outside) : Finset Outside := univ.filter (outside.Adj j)

private def outsideDegree (j : Outside) : Nat := (outsideNeighbors j).card

private def outsideCap (j : Outside) : Nat := 5 - outsideDegree j

private def outsideCross (U : Finset Outside) (j : Outside) : Nat := (U ∩ outsideNeighbors j).card

private def baselineDef (U : Finset Outside) : Nat := ∑ j ∈ U, spokeDeficit (outsideDegree j)

private def forcedShort (U : Finset Outside) : Nat :=
  ∑ j ∈ univ \ U, (2 - (outsideCross U j + outsideCap j))

private def bareShort (U : Finset Outside) : Nat := ∑ j ∈ univ \ U, (2 - outsideCross U j)

private def actualDef (U : Finset Outside) (total : Outside → Nat) : Nat :=
  ∑ j ∈ U, spokeDeficit (outsideDegree j + total j)

private def actualShort (U : Finset Outside) (chosen : Outside → Nat) : Nat :=
  ∑ j ∈ univ \ U, (2 - (outsideCross U j + chosen j))

/-- This tiny finite table depends only on the fixed eight outside
vertices. A singleton spends all four units at its forced lower bound. -/
private theorem outside_table : ∀ U : Finset Outside,
    (∀ j ∈ U, ∀ k ∈ U, ¬ outside.Adj j k) →
    U.card ≤ 4 ∧
    (baselineDef U + forcedShort U ≤ 4 → U.card = 1 ∨ U = lowPair) ∧
    (U.card = 1 → baselineDef U + forcedShort U = 4 ∧ bareShort U = forcedShort U + 8) := by
  decide +kernel

private theorem lowPair_card : lowPair.card = 2 := by decide +kernel

private theorem lowPair_bareShort : bareShort lowPair = 6 := by decide +kernel

private theorem outside_degree_table : ∀ j : Outside,
    outsideDegree j = if j ∈ lowPair then 3 else 4 := by
  decide +kernel

private theorem deficit_mono {a b : Nat} (hab : a ≤ b) : spokeDeficit a ≤ spokeDeficit b := by
  by_cases ha : a < 3
  · simp [spokeDeficit, ha]
  · have hb : ¬ b < 3 := by omega
    by_cases ha' : a < 4
    · by_cases hb' : b < 4 <;> simp [spokeDeficit, ha, hb, ha', hb']
    · have hb' : ¬ b < 4 := by omega
      simp [spokeDeficit, ha, hb, ha', hb']

private theorem scarce_deficit (n : Nat) (hn : n ≤ 1) : spokeDeficit (3 + n) = 1 + n := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl <;> decide

/-- A numerical projection of the global budget. `chosen` counts the old
neighbors selected at an outside vertex, and `total` counts all its old
neighbors. Once the outside table is checked, only two short arithmetic
cases remain. -/
private theorem outside_width_two
    (U : Finset Outside) (i d : Nat) (chosen total : Outside → Nat)
    (hIndependent : ∀ j ∈ U, ∀ k ∈ U, ¬ outside.Adj j k)
    (hi : i ≤ 5) (hWidth : 6 ≤ i + U.card)
    (hChosenCap : ∀ j, chosen j ≤ outsideCap j)
    (hOmittedCap : ∀ j ∈ U, total j ≤ 5 - i)
    (hOldZero : d = 0 → (∑ j, chosen j) ≤ i)
    (hBudget : d + actualDef U total + actualShort U chosen + (2 * (5 - i) - ∑ j ∈ U, total j) ≤ 4) :
    U = lowPair ∧ i = 5 := by
  have hDef : baselineDef U ≤ actualDef U total :=
    sum_le_sum fun j _ => deficit_mono (Nat.le_add_right (outsideDegree j) (total j))
  have hShort : forcedShort U ≤ actualShort U chosen := by
    refine sum_le_sum fun j _ => ?_
    have := hChosenCap j
    omega
  have hBare : bareShort U ≤ actualShort U chosen + ∑ j, chosen j := by
    calc
      _ ≤ ∑ j ∈ univ \ U, ((2 - (outsideCross U j + chosen j)) + chosen j) :=
        sum_le_sum fun j _ => by omega
      _ = actualShort U chosen + ∑ j ∈ univ \ U, chosen j := sum_add_distrib
      _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) _
  have hTable := outside_table U hIndependent
  rcases hTable.2.1 (by omega) with hOne | hPair
  · obtain ⟨hExact, hNeed⟩ := hTable.2.2 hOne
    have hZero : d = 0 := by omega
    have := hOldZero hZero
    omega
  · refine ⟨hPair, ?_⟩
    subst U
    rw [lowPair_card] at hWidth
    by_contra hiFive
    have hiFour : i = 4 := by omega
    have hZeroCap : total 0 ≤ 1 := by have := hOmittedCap 0 (by decide +kernel); omega
    have hOneCap : total 1 ≤ 1 := by have := hOmittedCap 1 (by decide +kernel); omega
    have hActual : actualDef lowPair total = 2 + total 0 + total 1 := by
      unfold actualDef lowPair
      rw [sum_insert (by decide : (0 : Outside) ∉ ({1} : Finset Outside)), sum_singleton]
      rw [outside_degree_table, outside_degree_table]
      have hZero : (0 : Outside) ∈ lowPair := by decide +kernel
      have hOne : (1 : Outside) ∈ lowPair := by decide +kernel
      rw [if_pos hZero, if_pos hOne, scarce_deficit _ hZeroCap, scarce_deficit _ hOneCap]
      omega
    have hTotal : (∑ j ∈ lowPair, total j) = total 0 + total 1 := by
      simp [lowPair, sum_insert (by decide : (0 : Outside) ∉ ({1} : Finset Outside))]
    rw [hActual, hTotal] at hBudget
    rw [lowPair_bareShort] at hBare
    have hZero : d = 0 := by omega
    have := hOldZero hZero
    omega

/-! Relating the aggregate numerics to the rooted graph. -/

private abbrev liftVertex := (rootMaskLabelEquiv 5 8).symm

private abbrev rootVertex : Vertex := liftVertex none

private abbrev oldVertex (i : Old) : Vertex := liftVertex (some (.inl i))

private abbrev outsideVertex (j : Outside) : Vertex := liftVertex (some (.inr j))

private def oldSelected (S : Finset Vertex) : Finset Old := univ.filter fun i => oldVertex i ∈ S

private def outsideSelected (S : Finset Vertex) : Finset Outside := univ.filter fun j => outsideVertex j ∈ S

private theorem adj_lift (rows : Rows) (i j : RootMaskVertex Old Outside) :
    (graph rows).Adj (liftVertex i) (liftVertex j) ↔ (rootMaskGraph outside rows).Adj i j := by
  simp only [graph, rootMaskFinGraph, SimpleGraph.comap_adj, Equiv.apply_symm_apply]

@[simp] private theorem adj_old_outside (rows : Rows) (i : Old) (j : Outside) :
    (graph rows).Adj (oldVertex i) (outsideVertex j) ↔ j ∈ rows i := by
  rw [adj_lift]
  rfl

@[simp] private theorem adj_outside_old (rows : Rows) (i : Old) (j : Outside) :
    (graph rows).Adj (outsideVertex j) (oldVertex i) ↔ j ∈ rows i := by
  rw [adj_lift]
  rfl

@[simp] private theorem adj_outside_outside (rows : Rows) (i j : Outside) :
    (graph rows).Adj (outsideVertex i) (outsideVertex j) ↔ outside.Adj i j := by
  rw [adj_lift]
  rfl

@[simp] private theorem adj_root_old (rows : Rows) (i : Old) : (graph rows).Adj rootVertex (oldVertex i) := by
  rw [adj_lift]
  trivial

@[simp] private theorem adj_old_root (rows : Rows) (i : Old) : (graph rows).Adj (oldVertex i) rootVertex :=
  (adj_root_old rows i).symm

@[simp] private theorem not_adj_outside_root (rows : Rows) (j : Outside) :
    ¬ (graph rows).Adj (outsideVertex j) rootVertex := by
  rw [adj_lift]
  exact id

@[simp] private theorem not_adj_old_old (rows : Rows) (i j : Old) :
    ¬ (graph rows).Adj (oldVertex i) (oldVertex j) := by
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
    (S ∩ neighbors rows (outsideVertex j)).card =
      outsideCross (outsideSelected S) j + attachments rows (oldSelected S) j := by
  have hOld : oldSelected (S ∩ neighbors rows (outsideVertex j)) =
      (oldSelected S).filter fun i => j ∈ rows i := by
    ext i
    simp [oldSelected, neighbors]
  have hOutside : outsideSelected (S ∩ neighbors rows (outsideVertex j)) =
      outsideSelected S ∩ outsideNeighbors j := by
    ext k
    simp [outsideSelected, neighbors, outsideNeighbors]
  have hRoot : rootVertex ∉ S ∩ neighbors rows (outsideVertex j) := by simp [neighbors]
  rw [selected_card, if_neg hRoot, Nat.zero_add, hOld, hOutside]
  exact Nat.add_comm _ _

private theorem cross_old (rows : Rows) (S : Finset Vertex) (i : Old) :
    (S ∩ neighbors rows (oldVertex i)).card =
      (if rootVertex ∈ S then 1 else 0) + (rows i ∩ outsideSelected S).card := by
  have hOld : oldSelected (S ∩ neighbors rows (oldVertex i)) = ∅ := by
    ext k
    simp [oldSelected, neighbors]
  have hOutside : outsideSelected (S ∩ neighbors rows (oldVertex i)) = rows i ∩ outsideSelected S := by
    ext j
    simp [outsideSelected, neighbors, and_comm]
  rw [selected_card, hOld, card_empty, Nat.add_zero, hOutside]
  simp [neighbors]

private theorem degree_outside (rows : Rows) (j : Outside) :
    (neighbors rows (outsideVertex j)).card = outsideDegree j + attachments rows univ j := by
  simpa [oldSelected, outsideSelected, outsideCross, outsideDegree] using
    cross_outside rows (univ : Finset Vertex) j

private theorem degree_old (rows : Rows) (i : Old) :
    (neighbors rows (oldVertex i)).card = 1 + (rows i).card := by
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
      oldShort rows (oldSelected S) (outsideSelected S) ≤ cost rows false S := by
  let d := fun v : Vertex => spokeDeficit (neighbors rows v).card
  let s := fun v : Vertex => 2 - (S ∩ neighbors rows v).card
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
  have hCost : cost rows false S = (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, s v := by
    simp [cost, d, s]
  omega

private theorem old_complement_card (O : Finset Old) : (univ \ O).card = 5 - O.card := by
  have hPart := card_sdiff_add_card_inter (univ : Finset Old) O
  simp only [univ_inter, card_univ, Fintype.card_fin] at hPart
  omega

private theorem attachments_bound (rows : Rows) (hDegree : ∀ v, (neighbors rows v).card ≤ 5)
    (O : Finset Old) (j : Outside) : attachments rows O j ≤ outsideCap j := by
  have h := hDegree (outsideVertex j)
  rw [degree_outside] at h
  have hSub : attachments rows O j ≤ attachments rows univ j := card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  unfold outsideCap
  omega

private theorem old_short_lower (rows : Rows) (O : Finset Old) (U : Finset Outside) :
    2 * (5 - O.card) - (∑ j ∈ U, attachments rows univ j) ≤ oldShort rows O U := by
  have hCross : (∑ i ∈ univ \ O, (rows i ∩ U).card) ≤ ∑ j ∈ U, attachments rows univ j := by
    rw [attachment_cut]
    apply sum_le_sum
    exact fun j _ => card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  have hOld : 2 * (5 - O.card) ≤ oldShort rows O U + ∑ i ∈ univ \ O, (rows i ∩ U).card := by
    change _ ≤ (∑ i ∈ univ \ O, (2 - (rows i ∩ U).card)) + ∑ i ∈ univ \ O, (rows i ∩ U).card
    rw [← sum_add_distrib, ← old_complement_card]
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := univ \ O) (fun i _ => show 2 ≤ (2 - (rows i ∩ U).card) + (rows i ∩ U).card by omega))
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

private theorem selected_structure (rows : Rows) (S : Finset Vertex)
    (hDegree : ∀ v, (neighbors rows v).card ≤ 5)
    (hIndependent : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph rows).Adj i j)
    (hWidth : 6 ≤ S.card) (hCost : cost rows false S ≤ 4) :
    rootVertex ∉ S ∧ oldSelected S = univ ∧ outsideSelected S = lowPair := by
  let U := outsideSelected S
  let O := oldSelected S
  have hUInd : ∀ j ∈ U, ∀ k ∈ U, ¬ outside.Adj j k := by
    intro j hj k hk hAdj
    exact hIndependent _ (mem_filter.mp hj).2 _ (mem_filter.mp hk).2 ((adj_outside_outside rows j k).mpr hAdj)
  have hRoot : rootVertex ∉ S := by
    intro hr
    have hOEmpty : O = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hIndependent _ hr _ (mem_filter.mp hi).2 (adj_root_old rows i)
    have hUCard := (outside_table U hUInd).1
    have hSplit := selected_card S
    change S.card = (if rootVertex ∈ S then 1 else 0) + O.card + U.card at hSplit
    rw [hOEmpty, card_empty, if_pos hr] at hSplit
    omega
  have hOCard : O.card ≤ 5 := by simpa using card_le_univ O
  have hSize : 6 ≤ O.card + U.card := by
    have hSplit := selected_card S
    change S.card = (if rootVertex ∈ S then 1 else 0) + O.card + U.card at hSplit
    rw [if_neg hRoot, Nat.zero_add] at hSplit
    exact hSplit ▸ hWidth
  have hOutsideCap (j : Outside) (hj : j ∈ U) : attachments rows univ j ≤ 5 - O.card := by
    rw [← old_complement_card]
    apply card_le_card
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _, fun hiO => ?_⟩
    exact hIndependent _ (mem_filter.mp hiO).2 _ (mem_filter.mp hj).2
      ((adj_old_outside rows i j).mpr (mem_filter.mp hi).2)
  have hBudget := global_cost_lower rows S hRoot
  have hShortLower := old_short_lower rows O U
  change oldDef rows O + actualDef U (attachments rows univ) +
    actualShort U (attachments rows O) + oldShort rows O U ≤ cost rows false S at hBudget
  obtain ⟨hUPair, hOFive⟩ := outside_width_two U O.card (oldDef rows O)
    (attachments rows O) (attachments rows univ) hUInd hOCard hSize (attachments_bound rows hDegree O)
    hOutsideCap (old_def_zero rows O) (by omega)
  refine ⟨hRoot, ?_, hUPair⟩
  exact O.eq_univ_of_card (by simpa using hOFive)

private theorem sided_columns : ∀ j : Outside, j ∉ lowPair → j ∈ A ∨ j ∈ B := by
  decide +kernel

private theorem adj_between_sides : ∀ j ∈ A, ∀ k ∈ B, outside.Adj j k := by
  decide +kernel

private theorem sides_card : A.card = 3 ∧ B.card = 3 := by
  decide +kernel

private theorem lowPair_cross : ∀ j : Outside, j ∉ lowPair → outsideCross lowPair j = 1 := by
  decide +kernel

private theorem omitted_column_card : (univ \ lowPair).card = 6 := by
  decide +kernel

private theorem side_cap (j : Outside) (hj : j ∉ lowPair) : outsideCap j = 1 := by
  simp [outsideCap, outside_degree_table, hj]

private theorem old_row_deficit (k : Nat) (hk : k ≤ 3) :
    spokeDeficit (1 + k) + (if 0 < k then 1 else 0) = k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- In topology 250 the global XII screen alone leaves side-pure,
pairwise-disjoint old rows, with at least four nonempty rows. The table
used in the proof concerns only the 256 possible outside supports. -/
theorem group250_global_structure {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hw : Witnesses rows selected rank) :
    (∀ i, rows i ⊆ A ∨ rows i ⊆ B) ∧
    (∀ i j, i ≠ j → Disjoint (rows i) (rows j)) ∧
    4 ≤ (univ.filter fun i => (rows i).Nonempty).card := by
  classical
  let S := selected false
  obtain ⟨hRoot, hOld, hOutside⟩ := selected_structure rows S hw.degree (hw.independent false)
    hw.globalLower hw.globalCost
  have hNoLow (i : Old) (j : Outside) (hj : j ∈ rows i) : j ∉ lowPair := by
    intro hjLow
    have hiO : i ∈ oldSelected S := by rw [hOld]; exact mem_univ _
    have hjU : j ∈ outsideSelected S := by rwa [hOutside]
    exact hw.independent false _ (mem_filter.mp hiO).2 _ (mem_filter.mp hjU).2
      ((adj_old_outside rows i j).mpr hj)
  have hSide (i : Old) : rows i ⊆ A ∨ rows i ⊆ B := by
    by_cases hi : rows i ⊆ A
    · exact Or.inl hi
    · right
      obtain ⟨k, hk, hkA⟩ := not_subset.mp hi
      have hkB := (sided_columns k (hNoLow i k hk)).resolve_left hkA
      intro j hj
      rcases sided_columns j (hNoLow i j hj) with hjA | hjB
      · exact (hw.independentRows i j hj k hk (adj_between_sides j hjA k hkB)).elim
      · exact hjB
  have hAttach (j : Outside) : attachments rows univ j ≤ outsideCap j :=
    attachments_bound rows hw.degree univ j
  have hDisjoint (i k : Old) (hne : i ≠ k) : Disjoint (rows i) (rows k) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    have hFew : attachments rows univ j ≤ 1 := (hAttach j).trans (side_cap j (hNoLow i j hj)).le
    have hPair : ({i, k} : Finset Old) ⊆ univ.filter fun o => j ∈ rows o := by
      intro o ho
      simp only [mem_insert, mem_singleton] at ho
      rcases ho with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹j ∈ rows _›⟩
    have hTwo := card_le_card hPair
    change ({i, k} : Finset Old).card ≤ attachments rows univ j at hTwo
    rw [card_pair_eq_two_iff.mpr hne] at hTwo
    omega
  have hNoLowAttach (j : Outside) (hj : j ∈ lowPair) : attachments rows univ j = 0 := by
    unfold attachments
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun i hi => hNoLow i j (mem_filter.mp hi).2 hj
  have hOutsideDef : actualDef lowPair (attachments rows univ) = 2 := by
    unfold actualDef
    calc
      _ = ∑ _ ∈ lowPair, (1 : Nat) := by
        apply sum_congr rfl
        intro j hj
        rw [outside_degree_table, if_pos hj, hNoLowAttach j hj]
        decide
      _ = _ := by simp [lowPair_card]
  have hAllSum : (∑ j ∈ univ \ lowPair, attachments rows univ j) = ∑ j, attachments rows univ j := by
    refine sum_subset (subset_univ _) fun j _ hj => hNoLowAttach j ?_
    simpa using hj
  have hOutsideShort : actualShort lowPair (attachments rows univ) + (∑ j, attachments rows univ j) = 6 := by
    rw [← hAllSum]
    unfold actualShort
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ univ \ lowPair, (1 : Nat) := by
        apply sum_congr rfl
        intro j hj
        have hjOff := (mem_sdiff.mp hj).2
        have hm : attachments rows univ j ≤ 1 := (hAttach j).trans (side_cap j hjOff).le
        rw [lowPair_cross j hjOff]
        omega
      _ = _ := by simp [omitted_column_card]
  have hNonempty : oldDef rows univ + (univ.filter fun i => (rows i).Nonempty).card = ∑ j, attachments rows univ j := by
    rw [← attachment_cut rows univ univ]
    simp only [inter_univ, oldDef]
    have hCount : (univ.filter fun i => (rows i).Nonempty).card =
        ∑ i, (if (rows i).Nonempty then 1 else 0) := by
      rw [← sum_filter]
      simp
    rw [hCount, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hRow : (rows i).card ≤ 3 := (hSide i).elim
      (fun h => (card_le_card h).trans sides_card.1.le)
      (fun h => (card_le_card h).trans sides_card.2.le)
    simpa only [card_pos] using old_row_deficit (rows i).card hRow
  have hLower := global_cost_lower rows S hRoot
  rw [hOld, hOutside, hOutsideDef] at hLower
  have hBudget : cost rows false S ≤ 4 := hw.globalCost
  exact ⟨hSide, hDisjoint, by omega⟩

end Erdos151.Order67.RootCoverageGroup250
