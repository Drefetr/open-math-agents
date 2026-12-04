import Order67RootCoverageGroup106AllOldLayout

/-! A small outside price table for the 0/A singleton layouts. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected sum_selected
  old_part_card attachments attachment_cut B A)

def attachedA (rows : Rows) : Finset Outside := A.filter fun j => 0 < attachments rows univ j

private def singletonPrice (U T : Finset Outside) : Nat :=
  (∑ j ∈ U, spokeDeficit (outsideDegree j)) +
    ∑ j ∈ (univ \ U).erase 0, (2 - (outsideCross U j + if j ∈ T then 1 else 0))

private def SingletonTable (T : Finset Outside) : Prop := ∀ U : Finset Outside,
    (U ⊆ B ∨ U ⊆ insert 0 A) → (0 : Outside) ∉ U →
    (U.card = 0 → 11 ≤ singletonPrice U T) ∧
    (U.card = 1 → 7 ≤ singletonPrice U T) ∧
    (U.card = 2 → (U ∩ T).card ≤ 1 → 5 ≤ singletonPrice U T) ∧
    (U.card = 2 → (U ∩ T).card = 0 → 6 ≤ singletonPrice U T) ∧
    (U.card = 3 → 5 ≤ singletonPrice U T) ∧
    (U.card = 4 → 4 ≤ singletonPrice U T)

private instance (T : Finset Outside) : Decidable (SingletonTable T) := by
  unfold SingletonTable
  infer_instance

private theorem table_none : SingletonTable ∅ := by decide +kernel
private theorem table_56 : SingletonTable {5, 6} := by decide +kernel
private theorem table_57 : SingletonTable {5, 7} := by decide +kernel
private theorem table_67 : SingletonTable {6, 7} := by decide +kernel
private theorem table_all : SingletonTable A := by decide +kernel

private theorem singleton_table {T : Finset Outside} (hSub : T ⊆ A) (hN : T.card ≠ 1) : SingletonTable T := by
  have hh : ∀ T : Finset Outside, T ⊆ A → T.card ≠ 1 →
      T = ∅ ∨ T = {5, 6} ∨ T = {5, 7} ∨ T = {6, 7} ∨ T = A := by decide +kernel
  rcases hh T hSub hN with rfl | rfl | rfl | rfl | rfl
  · exact table_none
  · exact table_56
  · exact table_57
  · exact table_67
  · exact table_all

private theorem singleton_root_lower {rows : Rows} {S : Finset Vertex}
    (hSub : ∀ i, rows i ⊆ insert 0 A) (hDegree : ∀ v, (neighbors outside rows v).card ≤ 5) :
    singletonPrice (outsideSelected S) (attachedA rows) ≤ cost outside rows true S := by
  let U := outsideSelected S
  let O := oldSelected S
  let Q := (univ \ S).erase rootVertex
  let d := fun v => spokeDeficit (neighbors outside rows v).card
  let p := fun v => 2 - (S ∩ neighbors outside rows v).card
  have hCost : cost outside rows true S = (∑ v ∈ S, d v) + ∑ v ∈ Q, p v := by
    have hRoot : rootVertex = 13 := by decide +kernel
    have hF : (univ \ S).filter (fun v => true = false ∨ v ≠ 13) = Q := by
      ext v
      simp [Q, hRoot, and_comm]
    simp only [cost, d, p, hF]
  have hDef : (∑ j ∈ U, spokeDeficit (outsideDegree j)) ≤ ∑ v ∈ S, d v := by
    have hBase := outside_def_lower rows d U (fun _ => le_rfl)
    have hS := sum_selected S d
    change (∑ v ∈ S, d v) = (if rootVertex ∈ S then d rootVertex else 0) + oldDef O d + outsideDef U d at hS
    omega
  have hOQ : outsideSelected Q = univ \ U := by
    ext j
    simp [outsideSelected, U, Q, outsideVertex, rootVertex]
  have hAtt (j : Outside) (h0 : j ≠ 0) : attachments rows O j ≤ if j ∈ attachedA rows then 1 else 0 := by
    have hCap := attachment_le rows hDegree O j
    by_cases ht : j ∈ attachedA rows
    · have hCapA : ∀ j ∈ A, outsideCap j = 1 := by decide +kernel
      rw [if_pos ht]
      rwa [hCapA j (mem_filter.mp ht).1] at hCap
    · rw [if_neg ht]
      by_contra! hn
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < attachments rows O j by omega)
      have hin := (mem_filter.mp hi).2
      have hjA := (mem_insert.mp (hSub i hin)).resolve_left h0
      have ha : 0 < attachments rows univ j := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hin⟩⟩
      exact ht (mem_filter.mpr ⟨hjA, ha⟩)
  have hShort : (∑ j ∈ (univ \ U).erase 0,
      (2 - (outsideCross U j + if j ∈ attachedA rows then 1 else 0))) ≤ ∑ v ∈ Q, p v := by
    have hSplit := sum_selected Q p
    rw [hOQ] at hSplit
    calc
      _ ≤ ∑ j ∈ (univ \ U).erase 0, p (outsideVertex j) := by
        apply sum_le_sum
        intro j hj
        dsimp [p]
        rw [cross_outside]
        have hb := hAtt j (mem_erase.mp hj).1
        change _ ≤ 2 - (outsideCross U j + attachments rows O j)
        omega
      _ ≤ ∑ j ∈ univ \ U, p (outsideVertex j) := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := by omega
  change (∑ j ∈ U, spokeDeficit (outsideDegree j)) +
    (∑ j ∈ (univ \ U).erase 0, (2 - (outsideCross U j + if j ∈ attachedA rows then 1 else 0))) ≤ _
  omega

private theorem selected_attached_A_bound {rows : Rows} {S : Finset Vertex}
    (hW : ∀ i, (rows i).card ≤ 1) (hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j) :
    (outsideSelected S ∩ attachedA rows).card ≤ 5 - (oldSelected S).card := by
  let Y := outsideSelected S ∩ attachedA rows
  let O := oldSelected S
  let Q : Finset Old := univ \ O
  rw [← old_part_card]
  change Y.card ≤ Q.card
  calc
    _ = ∑ _ ∈ Y, (1 : Nat) := by simp
    _ ≤ ∑ j ∈ Y, attachments rows Q j := by
      apply sum_le_sum
      intro j hj
      have hp := (mem_filter.mp (mem_inter.mp hj).2).2
      obtain ⟨i, hi⟩ := card_pos.mp hp
      have hIj := (mem_filter.mp hi).2
      have hNo : i ∉ O := fun hO => hI _ (mem_filter.mp hO).2 _ (mem_filter.mp (mem_inter.mp hj).1).2
        ((adj_old_outside rows i j).mpr hIj)
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hNo⟩, hIj⟩⟩
    _ = ∑ i ∈ Q, (rows i ∩ Y).card := (attachment_cut rows Q Y).symm
    _ ≤ ∑ _ ∈ Q, (1 : Nat) := sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (hW i)
    _ = _ := by simp

theorem no_singleton_root {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (h : Witnesses outside rows selected rank) (hSub : ∀ i, rows i ⊆ insert 0 A)
    (hW : ∀ i, (rows i).card ≤ 1) (hb : 2 ≤ attachments rows univ 0) (ha : (attachedA rows).card ≠ 1) : False := by
  let S := selected true
  let O := oldSelected S
  let U := outsideSelected S
  have hI : ∀ i ∈ S, ∀ j ∈ S, ¬ (graph outside rows).Adj i j := h.independent true
  have hOldNumber (i : Old) : oldVertex i = (Fin.castAdd 8 i).castSucc := by
    apply (rootMaskLabelEquiv 5 8).injective
    simp [oldVertex]
  have hOutNumber (j : Outside) : outsideVertex j = (Fin.natAdd 5 j).castSucc := by
    apply (rootMaskLabelEquiv 5 8).injective
    change (rootMaskLabelEquiv 5 8) ((rootMaskLabelEquiv 5 8).symm (some (.inr j))) = _
    rw [Equiv.apply_symm_apply, rootMaskLabelEquiv_outside]
  have hOld : O.card = (RootCoverageCircuit.rootRanks rank).1 := by
    simpa only [O, S, oldSelected, hOldNumber, RootCoverageCircuit.oldCount] using h.rootOld
  have hOut : U.card = (RootCoverageCircuit.rootRanks rank).2.1 := by
    simpa only [U, S, outsideSelected, hOutNumber, RootCoverageCircuit.outsideCount] using h.rootOutside
  have hO4 : 4 ≤ O.card := by fin_cases rank <;> norm_num [RootCoverageCircuit.rootRanks] at hOld ⊢ <;> omega
  have hNo0 : (0 : Outside) ∉ U := fun hz => by
    have hh : attachments rows univ 0 ≤ 5 - O.card := selected_attachment_upper hI hz
    omega
  have hSide : U ⊆ B ∨ U ⊆ insert 0 A := outsideSupportKind _ (fun i hi j hj ha =>
    hI _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((adj_outside_outside rows i j).mpr ha))
  have hUsed := selected_attached_A_bound hW hI
  change (U ∩ attachedA rows).card ≤ 5 - O.card at hUsed
  have hP := singleton_root_lower (S := S) hSub h.degree
  change singletonPrice U (attachedA rows) ≤ cost outside rows true S at hP
  have hRank : cost outside rows true S ≤ (RootCoverageCircuit.rootRanks rank).2.2 := h.rootCost
  have ht : SingletonTable (attachedA rows) := singleton_table (T := attachedA rows) (filter_subset _ _) ha
  obtain ⟨h0, h1, h2, h2', h3, h4⟩ := ht U hSide hNo0
  fin_cases rank
  · have hLower := h0 hOut
    change cost outside rows true S ≤ 10 at hRank
    omega
  · have hLower := h2 hOut (by change O.card = 4 at hOld; omega)
    change cost outside rows true S ≤ 4 at hRank
    omega
  · have hLower := h1 hOut
    change cost outside rows true S ≤ 5 at hRank
    omega
  · have hLower := h2' hOut (by change O.card = 5 at hOld; omega)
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
