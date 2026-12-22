import Order67RootMaskOrbit
import Order67ZeroMarkGlobalRank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Global XII excludes the (K_{4,4}) outside topology 251. -/

namespace Erdos151.Order67.RootCoverageGroup251

open Finset SimpleGraph
open scoped BigOperators

abbrev Old := Fin 5
abbrev Outside := Fin 8
abbrev Vertex := Fin 14
abbrev Rows := Old → Finset Outside

/-- Outside masks in the atlas's index-251 order. -/
def outsideMask : Outside → Nat := ![30, 225, 225, 225, 225, 30, 30, 30]

def outside : SimpleGraph Outside where
  Adj i j := (outsideMask i).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel outside.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

private def side (j : Outside) : Bool := decide (j ∈ ({0, 5, 6, 7} : Finset Outside))

private def sideSet (b : Bool) : Finset Outside := univ.filter fun j => side j = b

private theorem outside_adj_iff : ∀ i j, outside.Adj i j ↔ side i ≠ side j := by
  decide +kernel

private theorem side_card : ∀ b, (sideSet b).card = 4 := by decide +kernel

private theorem outside_degree : ∀ j, (univ.filter (outside.Adj j)).card = 4 := by
  decide +kernel

def graph (rows : Rows) : SimpleGraph Vertex := rootMaskFinGraph outside rows

instance (rows : Rows) : DecidableRel (graph rows).Adj :=
  inferInstanceAs (DecidableRel (rootMaskFinGraph outside rows).Adj)

def neighbors (rows : Rows) (v : Vertex) : Finset Vertex := univ.filter ((graph rows).Adj v)

private abbrev liftVertex := (rootMaskLabelEquiv 5 8).symm
private abbrev rootVertex : Vertex := liftVertex none
private abbrev oldVertex (i : Old) : Vertex := liftVertex (some (.inl i))
private abbrev outsideVertex (j : Outside) : Vertex := liftVertex (some (.inr j))

private def outsideEmbedding : Outside ↪ Vertex where
  toFun := outsideVertex
  inj' := fun _ _ h => Sum.inr.inj (Option.some.inj (liftVertex.injective h))

private def oldSelected (S : Finset Vertex) : Finset Old := univ.filter fun i => oldVertex i ∈ S
private def outsideSelected (S : Finset Vertex) : Finset Outside := univ.filter fun j => outsideVertex j ∈ S

private theorem adj_lift (rows : Rows) (i j : RootMaskVertex Old Outside) :
    (graph rows).Adj (liftVertex i) (liftVertex j) ↔ (rootMaskGraph outside rows).Adj i j := by
  simp only [graph, rootMaskFinGraph, SimpleGraph.comap_adj, Equiv.apply_symm_apply]

@[simp] private theorem adj_root_old (rows : Rows) (i : Old) : (graph rows).Adj rootVertex (oldVertex i) := by
  rw [adj_lift]
  trivial

@[simp] private theorem not_adj_outside_root (rows : Rows) (j : Outside) :
    ¬ (graph rows).Adj (outsideVertex j) rootVertex := by
  rw [adj_lift]
  exact id

@[simp] private theorem adj_outside_old (rows : Rows) (i : Old) (j : Outside) :
    (graph rows).Adj (outsideVertex j) (oldVertex i) ↔ j ∈ rows i := by
  rw [adj_lift]
  rfl

@[simp] private theorem adj_outside_outside (rows : Rows) (i j : Outside) :
    (graph rows).Adj (outsideVertex i) (outsideVertex j) ↔ outside.Adj i j := by
  rw [adj_lift]
  rfl

private theorem sum_vertex (f : Vertex → Nat) :
    (∑ v, f v) = f rootVertex + (∑ i, f (oldVertex i)) + ∑ j, f (outsideVertex j) := by
  rw [← Equiv.sum_comp liftVertex f]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Nat.add_assoc]

private theorem selected_card (S : Finset Vertex) :
    S.card = (if rootVertex ∈ S then 1 else 0) + (oldSelected S).card + (outsideSelected S).card := by
  have hCount : S.card = ∑ v, if v ∈ S then (1 : Nat) else 0 := by
    rw [← sum_filter]
    simp
  rw [hCount, sum_vertex]
  simp [oldSelected, outsideSelected]

private theorem cross_outside (rows : Rows) (S : Finset Vertex) (j : Outside) :
    (S ∩ neighbors rows (outsideVertex j)).card =
      ((oldSelected S).filter fun i => j ∈ rows i).card + ((outsideSelected S).filter (outside.Adj j)).card := by
  have hOld : oldSelected (S ∩ neighbors rows (outsideVertex j)) = (oldSelected S).filter (j ∈ rows ·) := by
    ext i
    simp [oldSelected, neighbors]
  have hOutside : outsideSelected (S ∩ neighbors rows (outsideVertex j)) =
      (outsideSelected S).filter (outside.Adj j) := by
    ext k
    simp [outsideSelected, neighbors]
  have hRoot : rootVertex ∉ S ∩ neighbors rows (outsideVertex j) := by simp [neighbors]
  rw [selected_card, if_neg hRoot, Nat.zero_add, hOld, hOutside]

private theorem degree_outside (rows : Rows) (j : Outside) :
    (neighbors rows (outsideVertex j)).card = 4 + (univ.filter fun i : Old => j ∈ rows i).card := by
  simpa [oldSelected, outsideSelected, outside_degree, Nat.add_comm] using
    cross_outside rows (univ : Finset Vertex) j

/-- A global XII support cannot occur when the eight outside highs induce
atlas topology 251. Every selected outside vertex costs two deficit units,
and every omitted vertex on its side costs at least one shortage unit. -/
theorem global_support_impossible {rows : Rows} {S : Finset Vertex}
    (hDegree : ∀ v, (neighbors rows v).card ≤ 5) (hSupport : ZeroMarkGlobalSupport (neighbors rows) S) : False := by
  classical
  let U := outsideSelected S
  let O := oldSelected S
  have hIndependent (i : Vertex) (hi : i ∈ S) (j : Vertex) (hj : j ∈ S) : ¬ (graph rows).Adj i j :=
    fun h => hSupport.independent i hi j hj (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hSame (u : Outside) (hu : u ∈ U) : U ⊆ sideSet (side u) := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hDiff
    exact hIndependent _ (mem_filter.mp hj).2 _ (mem_filter.mp hu).2
      ((adj_outside_outside rows j u).mpr ((outside_adj_iff j u).mpr hDiff))
  have hUCard : U.card ≤ 4 := by
    by_cases hu : U.Nonempty
    · obtain ⟨u, hu⟩ := hu
      exact (card_le_card (hSame u hu)).trans (side_card (side u)).le
    · rw [not_nonempty_iff_eq_empty.mp hu, card_empty]
      decide
  have hSplit : S.card = (if rootVertex ∈ S then 1 else 0) + O.card + U.card := selected_card S
  have hWidth := hSupport.widthLower
  have hRoot : rootVertex ∉ S := by
    intro hr
    have hEmpty : O = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hIndependent _ hr _ (mem_filter.mp hi).2 (adj_root_old rows i)
    rw [if_pos hr, hEmpty, card_empty] at hSplit
    omega
  have hOldCard : O.card ≤ 5 := by simpa using card_le_univ O
  have hUPos : 0 < U.card := by
    rw [if_neg hRoot, Nat.zero_add] at hSplit
    omega
  obtain ⟨u, hu⟩ := card_pos.mp hUPos
  let V := sideSet (side u) \ U
  have hVCard : V.card + U.card = 4 := by
    simpa only [V, inter_eq_right.mpr (hSame u hu), side_card] using
      card_sdiff_add_card_inter (sideSet (side u)) U
  let deficit := fun j : Vertex => 7 - zeroMarkDegreeFiveSpokeCap (neighbors rows j).card
  let shortage := fun j : Vertex => 2 - (S ∩ neighbors rows j).card
  have hDefOut (j : Outside) : deficit (outsideVertex j) = 2 := by
    have hd : 4 ≤ (neighbors rows (outsideVertex j)).card := by
      rw [degree_outside]
      exact Nat.le_add_right _ _
    simp [deficit, zeroMarkDegreeFiveSpokeCap, show ¬ (neighbors rows (outsideVertex j)).card < 3 by omega,
      Nat.not_lt.mpr hd]
  have hDef : 2 * U.card ≤ ∑ j ∈ S, deficit j := by
    have hSub : U.map outsideEmbedding ⊆ S := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hj
      exact (mem_filter.mp hk).2
    calc
      _ = ∑ j ∈ U, (2 : Nat) := by simp [Nat.mul_comm]
      _ = ∑ j ∈ U.map outsideEmbedding, deficit j := by
        rw [sum_map]
        exact sum_congr rfl fun j _ => (hDefOut j).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  have hShortSide (j : Outside) (hj : j ∈ V) : 1 ≤ shortage (outsideVertex j) := by
    have hjSide : side j = side u := (mem_filter.mp (mem_sdiff.mp hj).1).2
    have hNone : (U.filter (outside.Adj j)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact (outside_adj_iff j k).mp (mem_filter.mp hk).2
        (hjSide.trans (mem_filter.mp (hSame u hu (mem_filter.mp hk).1)).2.symm)
    have hOld : ((oldSelected S).filter fun i => j ∈ rows i).card ≤ 1 := by
      have hAll : ((oldSelected S).filter fun i => j ∈ rows i).card ≤
          (univ.filter fun i : Old => j ∈ rows i).card := by
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      have hd := hDegree (outsideVertex j)
      rw [degree_outside] at hd
      omega
    unfold shortage
    rw [cross_outside, show outsideSelected S = U from rfl, hNone, card_empty, Nat.add_zero]
    omega
  have hShort : V.card ≤ ∑ j ∈ univ \ S, shortage j := by
    have hVSub : V.map outsideEmbedding ⊆ univ \ S := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hj
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    calc
      _ = ∑ _ ∈ V, (1 : Nat) := by simp
      _ ≤ ∑ j ∈ V, shortage (outsideVertex j) := sum_le_sum hShortSide
      _ = ∑ j ∈ V.map outsideEmbedding, shortage j := by rw [sum_map]; rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hVSub (fun _ _ _ => Nat.zero_le _)
  have hBudget : (∑ j ∈ S, deficit j) + (∑ j ∈ univ \ S, shortage j) ≤ 4 := hSupport.budget
  omega

/-- Apply the abstract exclusion to an ambient independent XII with the
usual zero-mark packing hypotheses. -/
theorem ambient_excluded {n : Nat} {G : SimpleGraph (Fin n)} (e : Vertex ↪ Fin n)
    (rows : Rows) {K : Finset (Fin n)}
    (hBare : ∀ i j, j ∈ neighbors rows i ↔ Bare G (e i) (e j))
    (hInd : G.IsIndepSet K) (hSize : K.card = 12)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hDegree : ∀ i, (neighbors rows i).card ≤ 5)
    (hGrade : ∀ i, bareDegree G (e i) ≤ 10)
    (hZeroMark : ∀ i, bareContacts G (univ \ univ.map e) (e i) ≤ 7)
    (hNoTD : ∀ i, bareDegree G (e i) = 10 → bareContacts G (univ \ univ.map e) (e i) ≤ 5)
    (hFloor : 84 ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) : False :=
  global_support_impossible hDegree
    (zero_mark_global_rank e (neighbors rows) hBare hInd hSize hLow hDegree hGrade hZeroMark hNoTD hFloor).1

end Erdos151.Order67.RootCoverageGroup251
