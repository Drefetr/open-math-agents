import Order67ResidualRootDensityStronger
import Order67ResidualRootTriplePhysical
import Order67ResidualRootTripleWidths

/-! The remaining rooted cuts at orders fourteen and fifteen. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- Retain the widths allowed by the degree cap of eight and the total edge interval. -/
def residualRootTripleDensityWidths (d low limit : Nat) (outside neighbors : Array Nat) : List (List Nat) :=
  (residualRootWidthCandidates 8 d neighbors (residualRootEdgeBudget 8 d outside neighbors limit)).filter
    fun widths => decide (residualRootEdgeBudget 8 d outside neighbors low ≤ widths.sum) &&
      (List.range d).all fun i =>
        decide (widths[i]?.getD 0 ≤ 7 - residualRootNeighborDegree d neighbors i)

abbrev residualFourteenTripleWidths := residualRootTripleDensityWidths 5 39 40
abbrev residualFifteenTripleWidths := residualRootTripleDensityWidths 6 48 48

open Classical in
theorem residual_root_triple_density_actual_cut {n d low limit : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n) (hn : n = d + 9)
    (outside neighbors : Array Nat) (eS : Fin 8 ↪ Fin n) (eN : Fin d ↪ Fin n)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hOut : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside)ᶜ.Adj i j)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (hDensity : low ≤ G.edgeFinset.card) (hEdges : G.edgeFinset.card ≤ limit) :
    let masks := fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)
    ResidualRootCutModel 8 d outside neighbors (residualRootEdgeBudget 8 d outside neighbors limit) masks ∧
      ResidualRootTripleColumns 8 d neighbors masks ∧
      ((List.range d).map fun i => residualRootMaskCard 8 (masks i)) ∈
        residualRootTripleDensityWidths d low limit outside neighbors := by
  let masks := fun i => rootMaskCode (residualRootLabeledSelection G eS eN i)
  let widths := (List.range d).map fun i => residualRootMaskCard 8 (masks i)
  have hMin (x : Fin n) : d ≤ G.degree x := by
    have h := residual_degree_at_least_order_sub_nine hG hGc x
    omega
  have hMax (x : Fin n) : G.degree x ≤ 8 := by
    have hComp := residual_degree_at_least_order_sub_nine (G := Gᶜ) hGc
      (by simpa only [compl_compl] using hG) x
    have hBound : G.degree x < n := by simpa only [Fintype.card_fin] using G.degree_lt_card_verts x
    rw [G.degree_compl, Fintype.card_fin] at hComp
    omega
  obtain ⟨hCut, hPairWidth⟩ := residual_root_physical_model_and_width hG hGc v outside neighbors
    eS eN hS hN hOut hIn hMin hEdges
  refine ⟨hCut, residual_root_labeled_independent_triple_cover hGc neighbors eS eN hS hN hIn, ?_⟩
  change widths ∈ residualRootTripleDensityWidths d low limit outside neighbors
  apply List.mem_filter.mpr
  refine ⟨residual_root_model_widths_mem hCut hPairWidth, ?_⟩
  simp only [Bool.and_eq_true]
  constructor
  · apply decide_eq_true_eq.mpr
    have hCross := residual_root_labeled_cross_sum v eS eN hS hN
    have hPart := residual_root_edge_partition G v
    have hDeg : G.degree v = d := by
      rw [← G.card_neighborFinset_eq_degree, ← hN, card_map, card_univ, Fintype.card_fin]
    have hOutside := (residual_root_side_iso G _ eS hS (atlasGraphOfRows outside)ᶜ hOut).card_edgeFinset_eq
    have hInside := (residual_root_side_iso G _ eN hN (atlasGraphOfRows neighbors) hIn).card_edgeFinset_eq
    have hWidths : widths.sum = ((List.range d).map fun i => (residualRootLabeledSelection G eS eN i).card).sum := by
      simp [widths, masks, residual_root_mask_code_card]
    unfold residualRootEdgeBudget
    dsimp only at hPart
    rw [hOutside, hInside, hWidths, hCross]
    omega
  · apply List.all_eq_true.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    have hDegree := residual_root_labeled_degree_split v neighbors eS eN hS hN hIn ⟨i, hi'⟩
    have hTop := hMax (eN ⟨i, hi'⟩)
    change G.degree (eN ⟨i, hi'⟩) = 1 + residualRootNeighborDegree d neighbors i +
      (residualRootLabeledSelection G eS eN i).card at hDegree
    have hAt : widths[i]?.getD 0 = (residualRootLabeledSelection G eS eN i).card := by
      simp [widths, masks, hi', residual_root_mask_code_card]
    apply decide_eq_true_eq.mpr
    rw [hAt]
    omega

private def sideEmbedding {n k : Nat} {P : Finset (Fin n)} (e : Fin k ≃ P) : Fin k ↪ Fin n :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

private theorem map_sideEmbedding {n k : Nat} {P : Finset (Fin n)} (e : Fin k ≃ P) :
    univ.map (sideEmbedding e) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

/-- Finite cut obligation after the checked atlas and degree reductions. -/
def ResidualRootTripleCutExclusion (d low limit countN : Nat) (rowsN : Array (Array Nat))
    (goodN : List Nat) : Prop :=
  ∀ (iS : Fin 410) (iN : Fin countN),
    iS.val ∈ residualAtlasGood8 → iN.val ∈ goodN → ∀ {masks : Nat → Nat},
    let outside := atlasLevel8Rows[iS.val]?.getD #[]
    let neighbors := rowsN[iN.val]?.getD #[]
    ResidualRootCutModel 8 d outside neighbors (residualRootEdgeBudget 8 d outside neighbors limit) masks →
    ResidualRootTripleColumns 8 d neighbors masks →
    ((List.range d).map fun i => residualRootMaskCard 8 (masks i)) ∈
      residualRootTripleDensityWidths d low limit outside neighbors →
    False

set_option maxRecDepth 10000 in
theorem residual_root_triple_density_of_checked_cuts {n d low limit countN : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (hn : n = d + 9) (hSparse : 2 * limit < n * (n - 9 + 1)) (hDensity : low ≤ G.edgeFinset.card)
    (rowsN : Array (Array Nat)) (goodN : List Nat)
    (hAtlas : ∀ B : SimpleGraph (Fin d), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
      ∃ i : Fin countN, i.val ∈ goodN ∧ Nonempty (B ≃g atlasGraphOfRows (n := d) (rowsN[i.val]?.getD #[])))
    (hCuts : ResidualRootTripleCutExclusion d low limit countN rowsN goodN) : limit + 1 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  obtain ⟨v, hv⟩ := residual_sparse_attains_min_degree hG hGc (by omega)
  obtain ⟨iS, iN, hGoodS, hGoodN, eS, eN, hS, hN⟩ := residual_root_atlas_labels hG hGc v
    (by omega : G.degree v = d) (by omega : n = 8 + d + 1) atlasLevel8Rows rowsN
    residualAtlasGood8 goodN residual_atlas_cover_8 hAtlas
  obtain ⟨hCut, hCols, hWidths⟩ := residual_root_triple_density_actual_cut hG hGc v hn
    (atlasLevel8Rows[iS.val]?.getD #[]) (rowsN[iN.val]?.getD #[]) (sideEmbedding eS) (sideEmbedding eN)
    (map_sideEmbedding eS) (map_sideEmbedding eN) hS hN hDensity (by omega : _ ≤ limit)
  exact hCuts iS iN hGoodS hGoodN hCut hCols hWidths

abbrev ResidualFourteenTripleCutExclusion :=
  ResidualRootTripleCutExclusion 5 39 40 14 atlasLevel5Rows residualAtlasGood5

abbrev ResidualFifteenTripleCutExclusion :=
  ResidualRootTripleCutExclusion 6 48 48 38 atlasLevel6Rows residualAtlasGood6

theorem residual_fourteen_edges_ge_41_of_checked_triple_cuts {G : SimpleGraph (Fin 14)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hCuts : ResidualFourteenTripleCutExclusion) :
    41 ≤ G.edgeFinset.card :=
  residual_root_triple_density_of_checked_cuts hG hGc (by decide) (by decide)
    (residual_fourteen_edges_ge_39 hG hGc) atlasLevel5Rows residualAtlasGood5 residual_atlas_cover_5 hCuts

theorem residual_fifteen_edges_ge_49_of_checked_triple_cuts {G : SimpleGraph (Fin 15)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hCuts : ResidualFifteenTripleCutExclusion) :
    49 ≤ G.edgeFinset.card :=
  residual_root_triple_density_of_checked_cuts hG hGc (by decide) (by decide)
    (residual_fifteen_edges_ge_48 hG hGc) atlasLevel6Rows residualAtlasGood6 residual_atlas_cover_6 hCuts

end Erdos151.Order67
