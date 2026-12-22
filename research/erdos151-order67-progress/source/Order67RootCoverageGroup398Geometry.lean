import Order67RootCoverageCircuit
import Order67RootCoverageAmbient
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Root, old-row and outside projections for topology 398, with both
missing cross edges at the same outside vertex. -/
namespace Erdos151.Order67.RootCoverageGroup398

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open scoped BigOperators

def outsideMask : Outside → Nat := ![128, 224, 224, 224, 224, 30, 30, 31]

def outside : SimpleGraph Outside where
  Adj i j := (outsideMask i).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel outside.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

def B : Finset Outside := {0, 1, 2, 3, 4}
def A : Finset Outside := {5, 6, 7}
def regular : Finset Outside := B.erase 0
def weakA : Finset Outside := {5, 6}

def outsideNeighbors (j : Outside) : Finset Outside := univ.filter (outside.Adj j)
def outsideDegree (j : Outside) : Nat := (outsideNeighbors j).card
def outsideCap (j : Outside) : Nat := 5 - outsideDegree j
def outsideCross (U : Finset Outside) (j : Outside) : Nat := (U ∩ outsideNeighbors j).card

theorem outsideDegree_eq (j : Outside) : outsideDegree j =
    if j = 0 then 1 else if j ∈ B then 3 else if j ∈ weakA then 4 else 5 := by
  have h : ∀ j : Outside, outsideDegree j =
      if j = 0 then 1 else if j ∈ B then 3 else if j ∈ weakA then 4 else 5 := by decide +kernel
  exact h j

theorem B_card : B.card = 5 := by decide +kernel
theorem A_card : A.card = 3 := by decide +kernel
theorem regular_card : regular.card = 4 := by decide +kernel
theorem weakA_card : weakA.card = 2 := by decide +kernel

theorem A_eq : A = insert 7 weakA := by decide +kernel
theorem disjoint_sides : Disjoint B A := by decide +kernel
theorem out_partition : B ∪ A = univ := by decide +kernel

theorem isOutsideSplit (j : Outside) : j ∈ B ∨ j ∈ A := by
  have h : ∀ j : Outside, j ∈ B ∨ j ∈ A := by decide +kernel
  exact h j

theorem outsideSupportKind (U : Finset Outside)
    (hInd : ∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j) :
    U ⊆ B ∨ U ⊆ A ∨ U = {0, 5} ∨ U = {0, 6} ∨ U = {0, 5, 6} := by
  have h : ∀ U : Finset Outside, (∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j) →
      U ⊆ B ∨ U ⊆ A ∨ U = {0, 5} ∨ U = {0, 6} ∨ U = {0, 5, 6} := by decide +kernel
  exact h U hInd

abbrev liftVertex := (rootMaskLabelEquiv 5 8).symm

abbrev rootVertex : Vertex := liftVertex none

abbrev oldVertex (i : Old) : Vertex := liftVertex (some (.inl i))

abbrev outsideVertex (j : Outside) : Vertex := liftVertex (some (.inr j))

def oldSelected (S : Finset Vertex) : Finset Old := univ.filter fun i => oldVertex i ∈ S

def outsideSelected (S : Finset Vertex) : Finset Outside := univ.filter fun j => outsideVertex j ∈ S

theorem adj_lift (rows : Rows) (i j : RootMaskVertex Old Outside) :
    (graph outside rows).Adj (liftVertex i) (liftVertex j) ↔ (rootMaskGraph outside rows).Adj i j := by
  simp only [graph, rootMaskFinGraph, SimpleGraph.comap_adj, Equiv.apply_symm_apply]

@[simp] theorem adj_old_outside (rows : Rows) (i : Old) (j : Outside) :
    (graph outside rows).Adj (oldVertex i) (outsideVertex j) ↔ j ∈ rows i := by
  rw [adj_lift]
  rfl

@[simp] theorem adj_outside_old (rows : Rows) (i : Old) (j : Outside) :
    (graph outside rows).Adj (outsideVertex j) (oldVertex i) ↔ j ∈ rows i := by
  rw [adj_lift]
  rfl

@[simp] theorem adj_outside_outside (rows : Rows) (i j : Outside) :
    (graph outside rows).Adj (outsideVertex i) (outsideVertex j) ↔ outside.Adj i j := by
  rw [adj_lift]
  rfl

@[simp] theorem adj_root_old (rows : Rows) (i : Old) : (graph outside rows).Adj rootVertex (oldVertex i) := by
  rw [adj_lift]
  trivial

@[simp] theorem adj_old_root (rows : Rows) (i : Old) : (graph outside rows).Adj (oldVertex i) rootVertex :=
  (adj_root_old rows i).symm

@[simp] theorem not_adj_outside_root (rows : Rows) (j : Outside) :
    ¬ (graph outside rows).Adj (outsideVertex j) rootVertex := by
  rw [adj_lift]
  exact id

@[simp] theorem not_adj_old_old (rows : Rows) (i j : Old) :
    ¬ (graph outside rows).Adj (oldVertex i) (oldVertex j) := by
  rw [adj_lift]
  exact id

theorem sum_vertex (f : Vertex → Nat) :
    (∑ v, f v) = f rootVertex + (∑ i, f (oldVertex i)) + ∑ j, f (outsideVertex j) := by
  rw [← Equiv.sum_comp liftVertex f]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Nat.add_assoc]

theorem sum_selected (S : Finset Vertex) (f : Vertex → Nat) :
    (∑ v ∈ S, f v) = (if rootVertex ∈ S then f rootVertex else 0) +
      (∑ i ∈ oldSelected S, f (oldVertex i)) + ∑ j ∈ outsideSelected S, f (outsideVertex j) := by
  classical
  have hSum : (∑ v ∈ S, f v) = ∑ v, if v ∈ S then f v else 0 := by
    rw [← sum_filter]
    simp
  rw [hSum, sum_vertex]
  simp only [oldSelected, outsideSelected, sum_filter]

theorem selected_card (S : Finset Vertex) :
    S.card = (if rootVertex ∈ S then 1 else 0) + (oldSelected S).card + (outsideSelected S).card := by
  simpa only [sum_const, smul_eq_mul, Nat.mul_one] using sum_selected S (fun _ => 1)

@[simp] theorem oldSelected_compl (S : Finset Vertex) :
    oldSelected (univ \ S) = univ \ oldSelected S := by
  ext i
  simp [oldSelected]

@[simp] theorem outsideSelected_compl (S : Finset Vertex) :
    outsideSelected (univ \ S) = univ \ outsideSelected S := by
  ext j
  simp [outsideSelected]

def attachments (rows : Rows) (O : Finset Old) (j : Outside) : Nat :=
  (O.filter fun i => j ∈ rows i).card

theorem cross_outside (rows : Rows) (S : Finset Vertex) (j : Outside) :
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

theorem cross_old (rows : Rows) (S : Finset Vertex) (i : Old) :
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

theorem degree_outside (rows : Rows) (j : Outside) :
    (neighbors outside rows (outsideVertex j)).card = outsideDegree j + attachments rows univ j := by
  simpa [oldSelected, outsideSelected, outsideCross, outsideDegree] using
    cross_outside rows (univ : Finset Vertex) j

theorem degree_old (rows : Rows) (i : Old) :
    (neighbors outside rows (oldVertex i)).card = 1 + (rows i).card := by
  simpa [outsideSelected] using cross_old rows (univ : Finset Vertex) i

theorem attachment_cut (rows : Rows) (O : Finset Old) (U : Finset Outside) :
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

theorem cross_root (rows : Rows) (S : Finset Vertex) :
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

theorem outsideNeighbors_eq (j : Outside) : outsideNeighbors j =
    if j = 0 then {7} else if j ∈ B then A else if j ∈ weakA then regular else B := by
  have h : ∀ j : Outside, outsideNeighbors j =
      if j = 0 then {7} else if j ∈ B then A else if j ∈ weakA then regular else B := by decide +kernel
  exact h j

theorem attachment_le (rows : Rows) (hDegree : ∀ i, (neighbors outside rows i).card ≤ 5)
    (O : Finset Old) (j : Outside) : attachments rows O j ≤ outsideCap j := by
  have h := hDegree (outsideVertex j)
  rw [degree_outside] at h
  have hSub : attachments rows O j ≤ attachments rows univ j := card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  unfold outsideCap
  omega

theorem old_part_card (O : Finset Old) : (univ \ O).card = 5 - O.card := by
  have hPart := card_sdiff_add_card_inter (univ : Finset Old) O
  simp only [univ_inter, card_univ, Fintype.card_fin] at hPart
  omega

theorem B_part_card {U : Finset Outside} (hU : U ⊆ B) : (B \ U).card + U.card = 5 := by
  simpa only [inter_eq_right.mpr hU, B_card] using card_sdiff_add_card_inter B U

theorem row_sub_unsaturated (rows : Rows) (hDegree : ∀ i, (neighbors outside rows i).card ≤ 5)
    (i : Old) : rows i ⊆ B ∪ weakA := by
  intro j hj
  by_contra hNot
  simp only [mem_union, not_or] at hNot
  have hZero := attachment_le rows hDegree univ j
  have hNeZero : j ≠ 0 := fun heq => hNot.1 (heq.symm ▸ (by decide : (0 : Outside) ∈ B))
  simp only [outsideCap, outsideDegree_eq, if_neg hNeZero, if_neg hNot.1, if_neg hNot.2,
    Nat.sub_self] at hZero
  have hPos : 0 < attachments rows univ j := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  omega

theorem weakA_row_subset (rows : Rows) (hDegree : ∀ i, (neighbors outside rows i).card ≤ 5)
    (hRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ outside.Adj j k)
    {i : Old} {k : Outside} (hi : k ∈ rows i) (hk : k ∈ weakA) :
    rows i ⊆ ({0, 5, 6} : Finset Outside) := by
  intro j hj
  rcases mem_union.mp (row_sub_unsaturated rows hDegree i hj) with hjB | hjA
  · by_cases hj0 : j = 0
    · subst j
      decide +kernel
    · have hK0 : k ≠ 0 := fun heq => (show (0 : Outside) ∉ weakA by decide) (heq ▸ hk)
      have hKB : k ∉ B := fun h => Finset.disjoint_left.mp disjoint_sides h
        ((show weakA ⊆ A by decide +kernel) hk)
      have hn : outsideNeighbors k = regular := by rw [outsideNeighbors_eq, if_neg hK0, if_neg hKB, if_pos hk]
      have hReg : j ∈ outsideNeighbors k := by rw [hn]; exact mem_erase.mpr ⟨hj0, hjB⟩
      exact False.elim (hRows i k hi j hj (mem_filter.mp hReg).2)
  · exact (show weakA ⊆ ({0, 5, 6} : Finset Outside) by decide +kernel) hjA

theorem cross_B_same {U : Finset Outside} (hU : U ⊆ B) {j : Outside} (hj : j ∈ B) :
    outsideCross U j = 0 := by
  have hOut : ∀ j ∈ B, outsideNeighbors j ⊆ A := by decide +kernel
  have hEmpty : U ∩ outsideNeighbors j = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_sides.mono hU (hOut j hj))
  simp [outsideCross, hEmpty]

theorem cross_B_weakA {U : Finset Outside} (hU : U ⊆ B) {j : Outside} (hj : j ∈ weakA) :
    outsideCross U j = U.card - if (0 : Outside) ∈ U then 1 else 0 := by
  have ht : ∀ j ∈ weakA, outsideNeighbors j = regular := by decide +kernel
  have hEq : U ∩ outsideNeighbors j = U.erase 0 := by
    rw [ht j hj]
    ext k
    simp only [regular, mem_inter, mem_erase]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hU h.2⟩⟩
  rw [outsideCross, hEq]
  by_cases h : (0 : Outside) ∈ U <;> simp [h, card_erase_of_mem]

theorem cross_B_seven {U : Finset Outside} (hU : U ⊆ B) :
    outsideCross U 7 = U.card := by
  have hc : outsideNeighbors 7 = B := by decide +kernel
  simp [outsideCross, hc, inter_eq_left.mpr hU]

theorem cross_A_same {U : Finset Outside} (hU : U ⊆ A) {j : Outside} (hj : j ∈ A) :
    outsideCross U j = 0 := by
  have hN : ∀ j ∈ A, outsideNeighbors j ⊆ B := by decide +kernel
  have hEmpty : U ∩ outsideNeighbors j = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_sides.symm.mono hU (hN j hj))
  simp [outsideCross, hEmpty]

end Erdos151.Order67.RootCoverageGroup398
