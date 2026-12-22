import Order67RootCoverageGroup408Geometry
import Order67RootCoverageGroup408Arithmetic

/-! The global XII budget at topology 408. The projection accepts any pointwise
selected spoke deficit which dominates the optimistic degree-based deficit. -/
namespace Erdos151.Order67.RootCoverageGroup408

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open scoped BigOperators

def globalPrice (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat) : Nat :=
  (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, (2 - (S ∩ neighbors outside rows v).card)

def oldDef (O : Finset Old) (d : Vertex → Nat) : Nat := ∑ i ∈ O, d (oldVertex i)
def outsideDef (U : Finset Outside) (d : Vertex → Nat) : Nat := ∑ j ∈ U, d (outsideVertex j)

def outsideShort (rows : Rows) (O : Finset Old) (U : Finset Outside) : Nat :=
  ∑ j ∈ univ \ U, (2 - (outsideCross U j + attachments rows O j))

def oldShort (rows : Rows) (O : Finset Old) (U : Finset Outside) : Nat :=
  ∑ i ∈ univ \ O, (2 - (rows i ∩ U).card)

theorem global_price_lower (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hRoot : rootVertex ∉ S) :
    oldDef (oldSelected S) d + outsideDef (outsideSelected S) d +
      outsideShort rows (oldSelected S) (outsideSelected S) +
      oldShort rows (oldSelected S) (outsideSelected S) ≤ globalPrice rows S d := by
  let O := oldSelected S
  let U := outsideSelected S
  let s := fun v => 2 - (S ∩ neighbors outside rows v).card
  have hD := sum_selected S d
  rw [if_neg hRoot, Nat.zero_add] at hD
  change (∑ v ∈ S, d v) = oldDef O d + outsideDef U d at hD
  have hS := sum_selected (univ \ S) s
  rw [oldSelected_compl, outsideSelected_compl] at hS
  have hOld : (∑ i ∈ univ \ O, s (oldVertex i)) = oldShort rows O U := by
    simp only [s, oldShort, cross_old, if_neg hRoot, Nat.zero_add, U]
  have hOutside : (∑ j ∈ univ \ U, s (outsideVertex j)) = outsideShort rows O U := by
    simp only [s, outsideShort, cross_outside, O, U]
  change (∑ v ∈ univ \ S, s v) = (if rootVertex ∈ univ \ S then s rootVertex else 0) +
    (∑ i ∈ univ \ O, s (oldVertex i)) + ∑ j ∈ univ \ U, s (outsideVertex j) at hS
  rw [hOld, hOutside] at hS
  change oldDef O d + outsideDef U d + outsideShort rows O U + oldShort rows O U ≤
    (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, s v
  omega

private theorem outside_price_lower (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat) :
    outsideDef (outsideSelected S) d + outsideShort rows (oldSelected S) (outsideSelected S) ≤
      globalPrice rows S d := by
  let O := oldSelected S
  let U := outsideSelected S
  let s := fun v => 2 - (S ∩ neighbors outside rows v).card
  have hD := sum_selected S d
  have hS := sum_selected (univ \ S) s
  rw [outsideSelected_compl] at hS
  have hOut : (∑ j ∈ univ \ U, s (outsideVertex j)) = outsideShort rows O U := by
    simp only [s, outsideShort, cross_outside, O, U]
  change (∑ v ∈ S, d v) = (if rootVertex ∈ S then d rootVertex else 0) +
    (∑ i ∈ O, d (oldVertex i)) + outsideDef U d at hD
  change (∑ v ∈ univ \ S, s v) = (if rootVertex ∈ univ \ S then s rootVertex else 0) +
    (∑ i ∈ oldSelected (univ \ S), s (oldVertex i)) + ∑ j ∈ univ \ U, s (outsideVertex j) at hS
  rw [hOut] at hS
  change outsideDef U d + outsideShort rows O U ≤ (∑ v ∈ S, d v) + ∑ v ∈ univ \ S, s v
  omega

private theorem degree_deficit_large {h : Nat} (hh : 4 ≤ h) : spokeDeficit h = 2 := by
  unfold spokeDeficit
  rw [if_neg (by omega), if_neg (by omega)]

private theorem degree_deficit_B (rows : Rows) (d : Vertex → Nat)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v) {j : Outside} (hj : j ∈ B) :
    (if j = 0 then 0 else 1) + (if 0 < attachments rows univ j then 1 else 0) ≤ d (outsideVertex j) := by
  have h := hD (outsideVertex j)
  rw [degree_outside, outsideDegree_eq] at h
  by_cases h0 : j = 0 <;> simp only [h0, hj, if_true, if_false] at h ⊢
  all_goals
    unfold spokeDeficit at h
    split at h <;> (try split at h) <;> split <;> omega

/-- A selected outside support on the five-vertex side pays for each ordinary
column and for each selected column with any old attachment. -/
theorem outside_def_lower {rows : Rows} {d : Vertex → Nat} {U : Finset Outside} (hU : U ⊆ B)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v) :
    U.card - (if (0 : Outside) ∈ U then 1 else 0) +
      (U.filter fun j => 0 < attachments rows univ j).card ≤ outsideDef U d := by
  have hFirst : (∑ j ∈ U, (if j = (0 : Outside) then 0 else 1)) =
      U.card - if (0 : Outside) ∈ U then 1 else 0 := by
    have hErase : U.filter (fun j => j ≠ (0 : Outside)) = U.erase 0 := by
      ext j
      simp [and_comm]
    calc
      _ = ∑ j ∈ U.filter (fun j => j ≠ (0 : Outside)), (1 : Nat) := by
        rw [sum_filter]
        exact sum_congr rfl (fun _ _ => by split <;> simp_all)
      _ = _ := by
        rw [hErase]
        by_cases h0 : (0 : Outside) ∈ U <;> simp [h0, card_erase_of_mem]
  calc
    _ = ∑ j ∈ U, ((if j = (0 : Outside) then 0 else 1) +
        (if 0 < attachments rows univ j then 1 else 0)) := by
      rw [sum_add_distrib, hFirst, ← sum_filter]
      simp
    _ ≤ _ := sum_le_sum (fun j hj => degree_deficit_B rows d hD (hU hj))

private theorem A_only_impossible (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hBudget : globalPrice rows S d ≤ 4) (hU : outsideSelected S ⊆ A) : False := by
  let U := outsideSelected S
  let O := oldSelected S
  let price := fun j : Outside => if j ∈ U then d (outsideVertex j)
    else 2 - (outsideCross U j + attachments rows O j)
  have hPrice : ∑ j, price j = outsideDef U d + outsideShort rows O U := by
    have := sum_add_sum_compl U price
    have hF : (∑ j ∈ U, price j) = outsideDef U d := by
      exact sum_congr rfl (fun j hj => if_pos hj)
    have hN : (∑ j ∈ univ \ U, price j) = outsideShort rows O U := by
      exact sum_congr rfl (fun j hj => if_neg (mem_sdiff.mp hj).2)
    have hComp : Uᶜ = univ \ U := by rfl
    rw [hComp, hF, hN] at this
    exact this.symm
  have hA (j : Outside) (hj : j ∈ A) : (if j = 5 then 1 else 2) ≤ price j := by
    have h5 : 4 ≤ outsideDegree j := by
      have hA' : ∀ k ∈ A, 4 ≤ outsideDegree k := by decide +kernel
      exact hA' j hj
    by_cases hMem : j ∈ U
    · dsimp [price]
      rw [if_pos hMem]
      have hd := hD (outsideVertex j)
      rw [degree_outside, degree_deficit_large (by omega)] at hd
      split <;> omega
    · dsimp [price]
      rw [if_neg hMem, cross_A_same hU hj, Nat.zero_add]
      have ha := attachment_le rows hDegree O j
      have hd : outsideDegree j = if j = 5 then 4 else 5 := by
        have ht : ∀ k ∈ A, outsideDegree k = if k = 5 then 4 else 5 := by decide +kernel
        exact ht j hj
      unfold outsideCap at ha
      rw [hd] at ha
      split <;> simp_all <;> omega
  have hl : (∑ j ∈ A, (if j = 5 then 1 else 2)) ≤ ∑ j, price j :=
    (sum_le_sum hA).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
  have he : (∑ j ∈ A, (if j = 5 then (1 : Nat) else 2)) = 5 := by decide +kernel
  rw [he, hPrice] at hl
  have hLower := outside_price_lower rows S d
  change outsideDef U d + outsideShort rows O U ≤ _ at hLower
  omega

/-- No global support selects the root. Its outside rows select either only
the five-vertex side or the exceptional nonadjacent pair. -/
theorem global_root_omitted (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    (hWidth : 6 ≤ S.card) (hBudget : globalPrice rows S d ≤ 4) :
    rootVertex ∉ S ∧ (outsideSelected S ⊆ B ∨ outsideSelected S = {0, 5}) := by
  let U := outsideSelected S
  let O := oldSelected S
  have hIndU : ∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j := fun i hi j hj ha =>
    hInd _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha)
  have hu : U ⊆ B ∨ U = {0, 5} := by
    rcases outsideSupportKind U hIndU with hB | hA | hPair
    · exact Or.inl hB
    · exact False.elim (A_only_impossible rows S d hDegree hD hBudget hA)
    · exact Or.inr hPair
  refine ⟨?_, hu⟩
  intro hr
  have hEmpty : O = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
    hInd _ hr _ (mem_filter.mp hi).2 (adj_root_old rows i)
  have hSplit : S.card = (if rootVertex ∈ S then 1 else 0) + O.card + U.card := selected_card S
  rw [if_pos hr, hEmpty, card_empty] at hSplit
  rcases hu with hB | hPair
  · have hDout := outside_def_lower hB hD
    have hUnit : (if (0 : Outside) ∈ U then (1 : Nat) else 0) ≤ 1 := by split <;> decide
    have hSum := sum_selected S d
    change (∑ v ∈ S, d v) = (if rootVertex ∈ S then d rootVertex else 0) +
      (∑ i ∈ O, d (oldVertex i)) + outsideDef U d at hSum
    rw [if_pos hr] at hSum
    have hR := hD rootVertex
    have hR5 : (neighbors outside rows rootVertex).card = 5 := by
      simpa [oldSelected] using cross_root rows (univ : Finset Vertex)
    rw [hR5] at hR
    have hTwo : spokeDeficit 5 = 2 := by decide
    unfold globalPrice at hBudget
    omega
  · have hCard : U.card = 2 := by rw [hPair]; decide
    omega

theorem old_defs_point (rows : Rows) (O : Finset Old) (d : Vertex → Nat)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v) (i : Old) (hi : i ∈ O) :
    spokeDeficit (1 + (rows i).card) ≤ d (oldVertex i) ∧ d (oldVertex i) ≤ oldDef O d := by
  constructor
  · simpa only [degree_old] using hD (oldVertex i)
  · exact single_le_sum (f := fun j => d (oldVertex j)) (fun _ _ => Nat.zero_le _) hi

theorem old_def_zero_width (rows : Rows) (O : Finset Old) (d : Vertex → Nat)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hZero : oldDef O d = 0) (i : Old) (hi : i ∈ O) : (rows i).card ≤ 1 := by
  obtain ⟨hd, hle⟩ := old_defs_point rows O d hD i hi
  unfold spokeDeficit at hd
  split at hd <;> (try split at hd) <;> omega

theorem small_old_def_attachments (rows : Rows) (O : Finset Old) (Q : Finset Outside) (d : Vertex → Nat)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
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

theorem unattached_in_chosen_old {rows : Rows} {S : Finset Vertex}
    (hInd : ∀ v ∈ S, ∀ w ∈ S, ¬ (graph outside rows).Adj v w)
    {i : Old} (hi : i ∈ oldSelected S) {j : Outside} (hj : j ∈ outsideSelected S) : j ∉ rows i :=
  fun hij => hInd _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_old_outside rows i j).mpr hij)

private theorem qTwo_A5_bound (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k)
    (hU : outsideSelected S ⊆ B) (hTwo : (outsideSelected S).card = 2) (hSpecial : (0 : Outside) ∈ outsideSelected S) :
    (∑ j ∈ B \ outsideSelected S, attachments rows (oldSelected S) j) +
      attachments rows (oldSelected S) 5 ≤ (oldSelected S).card + oldDef (oldSelected S) d := by
  let Q := B \ outsideSelected S
  let O := oldSelected S
  have hQ : Q.card = 3 := by
    have hPart : Q.card + (outsideSelected S).card = 5 := B_part_card hU
    omega
  have hA5 : (∑ i ∈ O, (if (5 : Outside) ∈ rows i then 1 else 0)) = attachments rows O 5 := by
    rw [← sum_filter]
    simp [attachments]
  change (∑ j ∈ Q, attachments rows O j) + attachments rows O 5 ≤ O.card + oldDef O d
  rw [← attachment_cut, ← hA5, ← sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ O, (1 + d (oldVertex i)) := by
      apply sum_le_sum
      intro i hi
      by_cases hA : (5 : Outside) ∈ rows i
      · have hEmpty : rows i ∩ Q = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
          have hRow := A5_row_subset rows hDegree hRows i hA (mem_inter.mp hj).1
          have hjQ := mem_sdiff.mp (mem_inter.mp hj).2
          simp only [mem_insert, mem_singleton] at hRow
          rcases hRow with rfl | rfl
          · exact hjQ.2 hSpecial
          · exact (show (5 : Outside) ∉ B by decide) hjQ.1
        simp [hA, hEmpty]
      · have hCard : (rows i ∩ Q).card ≤ (rows i).card := card_le_card inter_subset_left
        have hCardQ : (rows i ∩ Q).card ≤ 3 := (card_le_card inter_subset_right).trans hQ.le
        have hd := (old_defs_point rows O d hD i hi).1
        unfold spokeDeficit at hd
        rw [if_neg hA, Nat.add_zero]
        split at hd <;> (try split at hd) <;> omega
    _ = _ := by simp [oldDef, sum_add_distrib]

theorem outside_short_exact_B (rows : Rows) (O : Finset Old) {U : Finset Outside} (hU : U ⊆ B)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5) :
    outsideShort rows O U = (∑ j ∈ B \ U, (2 - attachments rows O j)) + 2 * (2 - U.card) +
      (2 - (U.card - (if (0 : Outside) ∈ U then 1 else 0) + attachments rows O 5)) := by
  have hPartition : univ \ U = (B \ U) ∪ A := by
    ext j
    have hDisj : j ∈ A → j ∉ U := fun hjA hu => Finset.disjoint_left.mp disjoint_sides (hU hu) hjA
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hj
      exact (isOutsideSplit j).elim (fun h => Or.inl ⟨h, hj⟩) Or.inr
    · exact fun h => h.elim And.right hDisj
  have hDisj : Disjoint (B \ U) A := disjoint_sides.mono_left sdiff_subset
  have hs : A = insert 5 saturated := by decide +kernel
  unfold outsideShort
  rw [hPartition, sum_union hDisj, hs, sum_insert (by decide : (5 : Outside) ∉ saturated), ← Nat.add_assoc]
  have hLeft :
      (∑ j ∈ B \ U, (2 - (outsideCross U j + attachments rows O j))) =
        ∑ j ∈ B \ U, (2 - attachments rows O j) :=
    sum_congr rfl (fun j hj => by rw [cross_B_same hU (mem_sdiff.mp hj).1, Nat.zero_add])
  have hRight : (∑ j ∈ saturated, (2 - (outsideCross U j + attachments rows O j))) =
      2 * (2 - U.card) := by
    calc
      _ = ∑ _ ∈ saturated, (2 - U.card) := by
        apply sum_congr rfl
        intro j hj
        have hDeg : outsideDegree j = 5 := by
          have h : ∀ k ∈ saturated, outsideDegree k = 5 := by decide +kernel
          exact h j hj
        have hCap := attachment_le rows hDegree O j
        simp only [outsideCap, hDeg, Nat.sub_self] at hCap
        rw [cross_B_saturated hU hj, Nat.eq_zero_of_le_zero hCap, Nat.add_zero]
      _ = _ := by rw [sum_const, smul_eq_mul, saturated_card]
  rw [hRight, hLeft, cross_B_A5 hU]
  omega

private theorem old_short_lower (rows : Rows) (O : Finset Old) (U : Finset Outside) :
    (if O.card < 5 then 2 - (U.filter fun j => 0 < attachments rows univ j).card else 0) ≤
      oldShort rows O U := by
  by_cases hO : O.card < 5
  · rw [if_pos hO]
    have hMissing : (univ \ O).Nonempty := by
      apply card_pos.mp
      rw [old_part_card]
      omega
    obtain ⟨i, hi⟩ := hMissing
    have hBound : (rows i ∩ U).card ≤ (U.filter fun j => 0 < attachments rows univ j).card := by
      apply card_le_card
      intro j hj
      have hj' := mem_inter.mp hj
      exact mem_filter.mpr ⟨hj'.2, card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hj'.1⟩⟩⟩
    exact (Nat.sub_le_sub_left hBound 2).trans
      (single_le_sum (f := fun j => 2 - (rows j ∩ U).card) (fun _ _ => Nat.zero_le _) hi)
  · rw [if_neg hO]
    exact Nat.zero_le _

/-- A global support contained in the five-vertex outside side either selects
all old vertices or spends its full budget with four old vertices and three
outside vertices, including the endpoint of the missing edge. -/
theorem B_support_layout (rows : Rows) (S : Finset Vertex) (d : Vertex → Nat)
    (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5)
    (hD : ∀ v, spokeDeficit (neighbors outside rows v).card ≤ d v)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k)
    (hRoot : rootVertex ∉ S) (hU : outsideSelected S ⊆ B)
    (hWidth : 6 ≤ S.card) (hBudget : globalPrice rows S d ≤ 4) :
    let O := oldSelected S
    let U := outsideSelected S
    2 ≤ U.card ∧ (O = univ ∨ (O.card = 4 ∧ U.card = 3 ∧ (0 : Outside) ∈ U ∧
      oldDef O d = 0 ∧ 4 ≤ ∑ j ∈ B \ U, attachments rows O j)) := by
  let O := oldSelected S
  let U := outsideSelected S
  let Q := B \ U
  let e : Nat := if (0 : Outside) ∈ U then 1 else 0
  let t := (U.filter fun j => 0 < attachments rows univ j).card
  let a := attachments rows O 5
  let D := oldDef O d
  let L := ∑ j ∈ Q, attachments rows O j
  have hOCard : O.card ≤ 5 := by simpa using card_le_univ O
  have hUCard : U.card ≤ 5 := (card_le_card hU).trans B_card.le
  have he : e ≤ 1 ∧ e ≤ U.card := by
    unfold e
    split
    · exact ⟨le_rfl, card_pos.mpr ⟨0, by assumption⟩⟩
    · exact ⟨by decide, Nat.zero_le _⟩
  have ha : a ≤ 1 := by
    have := attachment_le rows hDegree O 5
    exact this.trans (by decide +kernel)
  have hSplit : S.card = (if rootVertex ∈ S then 1 else 0) + O.card + U.card := selected_card S
  rw [if_neg hRoot, Nat.zero_add] at hSplit
  have hSize : 6 ≤ O.card + U.card := hSplit ▸ hWidth
  have hQ := B_part_card hU
  have hQBound : 2 * (5 - U.card) - L ≤ ∑ j ∈ Q, (2 - attachments rows O j) := by
    have hSum : 2 * Q.card ≤ (∑ j ∈ Q, (2 - attachments rows O j)) + L := by
      unfold L
      rw [← sum_add_distrib]
      simpa [Nat.mul_comm] using sum_le_sum (s := Q)
        (fun j _ => show 2 ≤ (2 - attachments rows O j) + attachments rows O j by omega)
    change Q.card + U.card = 5 at hQ
    omega
  have hDout : U.card - e + t ≤ outsideDef U d := outside_def_lower hU hD
  have hSout : outsideShort rows O U = (∑ j ∈ Q, (2 - attachments rows O j)) +
      2 * (2 - U.card) + (2 - (U.card - e + a)) := outside_short_exact_B rows O hU hDegree
  have hSOld : (if O.card < 5 then 2 - t else 0) ≤ oldShort rows O U := old_short_lower rows O U
  have hPrice := global_price_lower rows S d hRoot
  change D + outsideDef U d + outsideShort rows O U + oldShort rows O U ≤ _ at hPrice
  have hBudget' : D + (U.card - e) + t + (if O.card < 5 then 2 - t else 0) +
      (2 * (5 - U.card) - L) + 2 * (2 - U.card) + (2 - (U.card - e + a)) ≤ 4 := by omega
  obtain ⟨hTwo, hCases⟩ := B_side_numeric O.card U.card e t a D L hOCard hUCard he ha hSize hBudget'
    (small_old_def_attachments rows O Q d hD)
    (fun hq heq => qTwo_A5_bound rows S d hDegree hD hRows hU hq (by
      by_contra hNot
      have he0 : e = 0 := if_neg hNot
      omega))
  refine ⟨hTwo, ?_⟩
  rcases hCases with hAll | ⟨hFour, hThree, hOne, hZero, hFourL⟩
  · exact Or.inl (O.eq_univ_of_card (by simpa using hAll))
  · have hz : (0 : Outside) ∈ U := by
      by_contra hz
      have he0 : e = 0 := if_neg hz
      omega
    exact Or.inr ⟨hFour, hThree, hz, hZero, hFourL⟩

end Erdos151.Order67.RootCoverageGroup408
