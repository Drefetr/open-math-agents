import Order67TenResidueRootedCaseCheck
import Order67TenResidueRootedLeaf
import Order67ResidualRootAtlasLabels

/-! Project a physical residue of order twelve and size 26 to a checked
minimum-degree rooted cut. -/

namespace Erdos151.Order67.TenResidueRooted

open Finset SimpleGraph

private theorem cross_cost_exact {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj] {s d : Nat}
    (v : Fin 12) (outside neighbors : Array Nat) (eS : Fin s ↪ Fin 12) (eN : Fin d ↪ Fin 12)
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hOut : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows outside)ᶜ.Adj i j)
    (hIn : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows neighbors).Adj i j)
    (hEdges : G.edgeFinset.card = 26) :
    ((List.range d).map fun i => residualRootMaskCard s (rootMaskCode (residualRootLabeledSelection G eS eN i))).sum =
      residualRootEdgeBudget s d outside neighbors 26 := by
  let isoS := residual_root_side_iso G _ eS hS (atlasGraphOfRows (n := s) outside)ᶜ hOut
  let isoN := residual_root_side_iso G _ eN hN (atlasGraphOfRows (n := d) neighbors) hIn
  have hES := isoS.card_edgeFinset_eq
  have hEN := isoN.card_edgeFinset_eq
  have hd : G.degree v = d := by rw [← G.card_neighborFinset_eq_degree, ← hN, card_map, card_univ, Fintype.card_fin]
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v +
    (G.induce (G.neighborFinset v : Set (Fin 12))).edgeFinset.card +
    (G.induce (Gᶜ.neighborFinset v : Set (Fin 12))).edgeFinset.card +
    ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card at hPart
  simp only [residual_root_mask_code_card, residual_root_labeled_cross_sum v eS eN hS hN, residualRootEdgeBudget]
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

abbrev SideAtlas (size count : Nat) (rows : Array (Array Nat)) (good : List Nat) : Prop :=
  ∀ B : SimpleGraph (Fin size), AtlasTriangleFree B → Bᶜ.CliqueFree 4 →
    ∃ i : Fin count, i.val ∈ good ∧ Nonempty (B ≃g atlasGraphOfRows (n := size) (rows[i.val]?.getD #[]))

theorem physical_bare_endpoints_le_five {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    {s d countS countN : Nat} {rowsS rowsN : Array (Array Nat)} {goodS goodN : List Nat}
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hEdges : G.edgeFinset.card = 26)
    (v : Fin 12) (hv : G.degree v = d) (hSize : 12 = s + d + 1) (hMin : ∀ x, d ≤ G.degree x)
    (coverS : SideAtlas s countS rowsS goodS) (coverN : SideAtlas d countN rowsN goodN)
    (checked : CheckedRootPair s d countS countN rowsS rowsN goodS goodN) :
    (bareIncidentVertices G).card ≤ 5 := by
  obtain ⟨iS, iN, hGoodS, hGoodN, eS, eN, hOut, hIn⟩ :=
    residual_root_atlas_labels hG hGc v hv hSize rowsS rowsN goodS goodN coverS coverN
  let outside := rowsS[iS.val]?.getD #[]
  let neighbors := rowsN[iN.val]?.getD #[]
  obtain ⟨model, pairWidth⟩ := residual_root_physical_model_and_width hG hGc v outside neighbors
    (sideEmbedding eS) (sideEmbedding eN) (map_sideEmbedding eS) (map_sideEmbedding eN) hOut hIn hMin hEdges.le
  have hCost := cross_cost_exact v outside neighbors (sideEmbedding eS) (sideEmbedding eN)
    (map_sideEmbedding eS) (map_sideEmbedding eN) hOut hIn hEdges
  have hCheck := checked iS iN hGoodS hGoodN model pairWidth hCost
  exact leaf_sound hGc v outside neighbors (sideEmbedding eS) (sideEmbedding eN)
    (map_sideEmbedding eS) (map_sideEmbedding eN) hOut hIn hCheck

end Erdos151.Order67.TenResidueRooted
