import Order67ResidualRootAtlasLabels
import Order67ResidualRootCutCoverage
import Order67ResidualDensityTwelveFourRootProjection

/-! Graph-level density bounds from the complete rooted cut certificates. -/
namespace Erdos151.Order67

open Finset SimpleGraph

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

private abbrev SideAtlas (size count : Nat) (rows : Array (Array Nat)) (good : List Nat) : Prop :=
  ∀ B : SimpleGraph (Fin size), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
    ∃ i : Fin count, i.val ∈ good ∧
      Nonempty (B ≃g atlasGraphOfRows (n := size) (rows[i.val]?.getD #[]))

private abbrev RootCutCoverage (s d countS countN limit : Nat) (rowsS rowsN : Array (Array Nat))
    (goodS goodN : List Nat) : Prop :=
  ∀ (iS : Fin countS) (iN : Fin countN), iS.val ∈ goodS → iN.val ∈ goodN → ∀ {masks : Nat → Nat},
    let outside := rowsS[iS.val]?.getD #[]
    let neighbors := rowsN[iN.val]?.getD #[]
    ResidualRootCutModel s d outside neighbors (residualRootEdgeBudget s d outside neighbors limit) masks →
      ResidualRootPairWidthBound s d neighbors masks → False

private theorem residual_root_edge_limit_false {n s d countS countN limit : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (v : Fin n) (hv : G.degree v = d) (hn : n = s + d + 1)
    (hMin : ∀ x, d ≤ G.degree x) (hLimit : G.edgeFinset.card ≤ limit)
    {rowsS rowsN : Array (Array Nat)} {goodS goodN : List Nat}
    (hCoverS : SideAtlas s countS rowsS goodS) (hCoverN : SideAtlas d countN rowsN goodN)
    (hCuts : RootCutCoverage s d countS countN limit rowsS rowsN goodS goodN) : False := by
  obtain ⟨iS, iN, hGoodS, hGoodN, eS, eN, hS, hN⟩ :=
    residual_root_atlas_labels hG hGc v hv hn rowsS rowsN goodS goodN hCoverS hCoverN
  obtain ⟨model, pairWidth⟩ := residual_root_physical_model_and_width hG hGc v
    (rowsS[iS.val]?.getD #[]) (rowsN[iN.val]?.getD #[]) (sideEmbedding eS) (sideEmbedding eN)
    (map_sideEmbedding eS) (map_sideEmbedding eN) hS hN hMin hLimit
  exact hCuts iS iN hGoodS hGoodN model pairWidth

/-- Apply a checked rooted cut certificate when the handshaking bound
forces the minimum-degree root to have eight nonneighbors. -/
theorem residual_root_eight_side_limit_false {n d countN limit : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (hn : n = d + 9) (hLimit : G.edgeFinset.card ≤ limit) (hSmall : 2 * limit < n * (n - 9 + 1))
    {rowsN : Array (Array Nat)} {goodN : List Nat} (hCoverN : SideAtlas d countN rowsN goodN)
    (hCuts : RootCutCoverage 8 d 410 countN limit atlasLevel8Rows rowsN residualAtlasGood8 goodN) :
    False := by
  have hSparse : 2 * G.edgeFinset.card < n * (n - 9 + 1) := by omega
  obtain ⟨v, hv⟩ := residual_sparse_attains_min_degree hG hGc hSparse
  have hMin (x : Fin n) : d ≤ G.degree x := by
    have h := residual_degree_at_least_order_sub_nine hG hGc x
    omega
  exact residual_root_edge_limit_false hG hGc v (by omega) (by omega) hMin hLimit
    residual_atlas_cover_8 hCoverN hCuts

theorem residual_twelve_edges_ge_26 {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 26 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hMin (v : Fin 12) : 4 ≤ G.degree v := by
    by_contra! hLess
    have h := residual_degree_at_least_order_sub_nine hG hGc v
    have hThree : G.degree v = 3 := by omega
    have hEdges := residual_twelve_edges_of_degree_three hG hGc hThree
    omega
  have hExists : ∃ v, G.degree v = 4 := by
    by_contra! hMissing
    have hFive (v : Fin 12) : 5 ≤ G.degree v := by
      have h := hMin v
      have hn := hMissing v
      omega
    have hSum := sum_le_sum (s := (univ : Finset (Fin 12))) (fun v _ => hFive v)
    simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hSum
    rw [G.sum_degrees_eq_twice_card_edges] at hSum
    omega
  obtain ⟨v, hv⟩ := hExists
  exact residual_root_edge_limit_false hG hGc v hv (by decide) hMin (by omega)
    residual_atlas_cover_7 residual_atlas_cover_4 residual_root_cut_coverage_12

theorem residual_thirteen_edges_ge_33 {G : SimpleGraph (Fin 13)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 33 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  exact residual_root_eight_side_limit_false hG hGc (by decide) (by omega) (by decide)
    residual_atlas_cover_4 residual_root_cut_coverage_13

theorem residual_fourteen_edges_ge_39 {G : SimpleGraph (Fin 14)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 39 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  exact residual_root_eight_side_limit_false hG hGc (by decide) (by omega) (by decide)
    residual_atlas_cover_5 residual_root_cut_coverage_14

theorem residual_fifteen_edges_ge_47 {G : SimpleGraph (Fin 15)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 47 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  exact residual_root_eight_side_limit_false hG hGc (by decide) (by omega) (by decide)
    residual_atlas_cover_6 residual_root_cut_coverage_15

end Erdos151.Order67
