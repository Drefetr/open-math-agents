import Order67ResidualRootAtlasLabels
import Order67ResidualRootTriplePhysical

/-! Physical constraints on the cut at a degree-seven root of a sixteen-vertex `(4,4)` graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The numbers of root neighbors that meet each labeled nonneighbor. -/
def residualSixteenColumnCount (masks : Nat → Nat) (j : Nat) : Nat :=
  ((List.range 7).filter fun i => (masks i).testBit j).length

structure ResidualSixteenCutModel (outside neighbors : Array Nat) (masks : Nat → Nat) : Prop where
  cut : ResidualRootCutModel 8 7 outside neighbors (residualRootEdgeBudget 8 7 outside neighbors 59) masks
  pairWidth : ResidualRootPairWidthBound 8 7 neighbors masks
  rowUpper : ∀ i < 7, residualRootMaskCard 8 (masks i) ≤ 7 - residualRootNeighborDegree 7 neighbors i
  columnDegrees : ∀ j : Fin 8, residualRootNeighborDegree 8 outside j.val ≤ residualSixteenColumnCount masks j.val ∧
    residualSixteenColumnCount masks j.val ≤ residualRootNeighborDegree 8 outside j.val + 1
  columnTriples : ∀ (i j k : Fin 7) (z : Fin 8), i < j → j < k →
    residualRootAdj neighbors i.val j.val = false → residualRootAdj neighbors i.val k.val = false →
    residualRootAdj neighbors j.val k.val = false →
    ((masks i.val).testBit z.val || (masks j.val).testBit z.val || (masks k.val).testBit z.val) = true

private theorem sixteen_degree_bounds {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin 16) : 7 ≤ G.degree v ∧ G.degree v ≤ 8 := by
  have hComp := residual_degree_at_least_order_sub_nine (G := Gᶜ) hGc
    (by simpa only [compl_compl] using hG) v
  rw [G.degree_compl, Fintype.card_fin] at hComp
  exact ⟨residual_degree_at_least_order_sub_nine hG hGc v, by omega⟩

open Classical in
theorem residual_sixteen_physical_model {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin 16)
    (outside neighbors : Array Nat) (eS : Fin 8 ↪ Fin 16) (eN : Fin 7 ↪ Fin 16)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hOut : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside)ᶜ.Adj i j)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (hEdges : G.edgeFinset.card ≤ 59) :
    ResidualSixteenCutModel outside neighbors (fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)) := by
  let m := fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)
  have hBit (i : Fin 7) (j : Fin 8) : (m i.val).testBit j.val = true ↔ G.Adj (eN i) (eS j) :=
    residual_root_labeled_cross_bit eS eN i j
  have hSs (j : Fin 8) : Gᶜ.Adj v (eS j) := by
    apply (Gᶜ.mem_neighborFinset _ _).mp
    rw [← hS]
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  obtain ⟨hCut, hWidth⟩ := residual_root_physical_model_and_width hG hGc v outside neighbors eS eN
    hS hN hOut hIn (fun x => (sixteen_degree_bounds hG hGc x).1) hEdges
  refine ⟨hCut, hWidth, ?_, ?_, ?_⟩
  · intro i hi
    let x : Fin 7 := ⟨i, hi⟩
    have h := residual_root_labeled_degree_split v neighbors eS eN hS hN hIn x
    have hTop := (sixteen_degree_bounds hG hGc (eN x)).2
    change G.degree (eN x) = 1 + residualRootNeighborDegree 7 neighbors i +
      (residualRootLabeledSelection G eS eN i).card at h
    change residualRootMaskCard 8 (rootMaskCode (residualRootLabeledSelection G eS eN i)) ≤ _
    rw [residual_root_mask_code_card]
    omega
  · intro j
    let B : SimpleGraph (Fin 8) := atlasGraphOfRows outside
    have hCompOut (i k : Fin 8) : Gᶜ.Adj (eS i) (eS k) ↔ B.Adj i k := by
      by_cases hk : i = k
      · subst k
        simp
      rw [G.compl_adj, and_iff_right (eS.injective.ne hk), hOut, B.compl_adj, and_iff_right hk, not_not]
    have hInternal : ((Gᶜ.neighborFinset v).filter (Gᶜ.Adj (eS j))).card = residualRootNeighborDegree 8 outside j := by
      rw [residual_labeled_filter_card eS _ hS, residual_root_neighbor_degree_count, ← B.card_neighborFinset_eq_degree]
      congr 1
      ext i
      simp [hCompOut]
    have hOther : ((G.neighborFinset v).filter (Gᶜ.Adj (eS j))).card =
        (univ.filter (fun i : Fin 7 => ¬ (m i.val).testBit j.val = true)).card := by
      rw [residual_labeled_filter_card eN _ hN]
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, G.compl_adj, hBit]
      rw [and_iff_right (residual_root_labeled_side_separation hS hN i j)]
      exact not_congr (G.adj_comm _ _)
    have hPart := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7)))
      (fun i => (m i.val).testBit j.val = true)
    rw [← hOther, card_univ, Fintype.card_fin] at hPart
    have hCount : residualSixteenColumnCount m j.val =
        (univ.filter (fun i : Fin 7 => (m i.val).testBit j.val = true)).card :=
      residual_range_filter_card 7 (fun i => (m i).testBit j.val)
    rw [← hCount] at hPart
    have hNN : Gᶜᶜ.neighborFinset v = G.neighborFinset v := by
      ext x
      simp only [mem_neighborFinset, compl_compl]
    have hDeg := residual_root_neighbor_degree Gᶜ v (eS j) (hSs j)
    rw [hNN, hInternal] at hDeg
    have hTop := sixteen_degree_bounds (G := Gᶜ) hGc (by simpa only [compl_compl] using hG) (eS j)
    change residualRootNeighborDegree 8 outside j ≤ residualSixteenColumnCount m j.val ∧
      residualSixteenColumnCount m j.val ≤ residualRootNeighborDegree 8 outside j + 1
    exact ⟨by omega, by omega⟩
  · exact residual_root_labeled_independent_triple_cover hGc neighbors eS eN hS hN hIn

private def rootSideEmbedding {n k : Nat} {P : Finset (Fin n)} (e : Fin k ≃ P) : Fin k ↪ Fin n :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

private theorem map_rootSideEmbedding {n k : Nat} {P : Finset (Fin n)} (e : Fin k ≃ P) :
    univ.map (rootSideEmbedding e) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

/-- The finite obligation at a degree-seven root of a graph with at most 59 edges. -/
def ResidualSixteenCutExclusion : Prop :=
  ∀ (iS : Fin 410) (iN : Fin 107), iS.val ∈ residualAtlasGood8 → iN.val ∈ residualAtlasGood7 →
    ∀ {masks : Nat → Nat},
      ResidualSixteenCutModel (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel7Rows[iN.val]?.getD #[]) masks → False

theorem residual_sixteen_edges_ge_60_of_checked_cuts {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (checked : ResidualSixteenCutExclusion) :
    60 ≤ G.edgeFinset.card := by
  by_contra! hEdges
  obtain ⟨v, hv⟩ := residual_sparse_attains_min_degree hG hGc (by omega)
  have hSeven : G.degree v = 7 := hv
  obtain ⟨iS, iN, hGoodS, hGoodN, eS, eN, hOut, hIn⟩ :=
    residual_root_atlas_labels hG hGc v hSeven (by decide) atlasLevel8Rows atlasLevel7Rows
      residualAtlasGood8 residualAtlasGood7 residual_atlas_cover_8 residual_atlas_cover_7
  exact checked iS iN hGoodS hGoodN (residual_sixteen_physical_model hG hGc v
    (atlasLevel8Rows[iS.val]?.getD #[]) (atlasLevel7Rows[iN.val]?.getD #[])
    (rootSideEmbedding eS) (rootSideEmbedding eN) (map_rootSideEmbedding eS) (map_rootSideEmbedding eN)
    hOut hIn (by omega))

end Erdos151.Order67
