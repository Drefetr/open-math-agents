import Order67RootCoverageGroup398Geometry

/-! Rooted geometry of topology 106, the disjoint union of K₃,₄ and one vertex. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows Witnesses graph neighbors cost spokeDeficit)
open RootCoverageGroup398 (liftVertex rootVertex oldVertex outsideVertex oldSelected outsideSelected
  selected_card sum_selected oldSelected_compl outsideSelected_compl attachments attachment_cut
  old_part_card B_part_card B A regular B_card A_card regular_card disjoint_sides)
open scoped BigOperators

def outsideMask : Outside → Nat := ![0, 224, 224, 224, 224, 30, 30, 30]

def outside : SimpleGraph Outside where
  Adj i j := (outsideMask i).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel outside.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

def outsideNeighbors (j : Outside) : Finset Outside := univ.filter (outside.Adj j)
def outsideDegree (j : Outside) : Nat := (outsideNeighbors j).card
def outsideCap (j : Outside) : Nat := 5 - outsideDegree j
def outsideCross (U : Finset Outside) (j : Outside) : Nat := (U ∩ outsideNeighbors j).card

private theorem outside_degree_table : ∀ j : Outside, outsideDegree j =
    if j = 0 then 0 else if j ∈ regular then 3 else 4 := by decide +kernel

theorem outsideDegree_eq (j : Outside) : outsideDegree j =
    if j = 0 then 0 else if j ∈ regular then 3 else 4 := outside_degree_table j

private theorem independent_side_table : ∀ U : Finset Outside,
    (∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j) → U ⊆ B ∨ U ⊆ insert 0 A := by decide +kernel

theorem outsideSupportKind (U : Finset Outside)
    (hInd : ∀ i ∈ U, ∀ j ∈ U, ¬ outside.Adj i j) : U ⊆ B ∨ U ⊆ insert 0 A :=
  independent_side_table U hInd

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

theorem attachment_le (rows : Rows) (hDegree : ∀ i, (neighbors outside rows i).card ≤ 5)
    (O : Finset Old) (j : Outside) : attachments rows O j ≤ outsideCap j := by
  have h := hDegree (outsideVertex j)
  rw [degree_outside] at h
  have hSub : attachments rows O j ≤ attachments rows univ j := card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  unfold outsideCap
  omega

end Erdos151.Order67.RootCoverageGroup106
