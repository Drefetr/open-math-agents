import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedDegreeThree

/-! Transfer checked rooted row coverage back to an actual tight residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TenResidueRooted

def ResidualTwelveExactCutsCovered (s d countS countN : Nat) (rowsS rowsN : Array (Array Nat))
    (goodS goodN : List Nat) : Prop :=
  ∀ (iS : Fin countS) (iN : Fin countN), iS.val ∈ goodS → iN.val ∈ goodN → ∀ masks : Nat → Nat,
    let outside := rowsS[iS.val]?.getD #[]
    let neighbors := rowsN[iN.val]?.getD #[]
    let budget := residualRootEdgeBudget s d outside neighbors 26
    let H := residualRootGraph s d outside neighbors masks
    ResidualRootCutModel s d outside neighbors budget masks →
    ResidualRootPairWidthBound s d neighbors masks →
    ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum = budget →
    (∀ x, d ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B)

private def atlasSideEmbedding {k : Nat} {P : Finset (Fin 12)} (e : Fin k ≃ P) : Fin k ↪ Fin 12 :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

private theorem map_atlasSideEmbedding {k : Nat} {P : Finset (Fin 12)} (e : Fin k ≃ P) :
    univ.map (atlasSideEmbedding e) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

open Classical in
private theorem tight_twelve_root_atlas_cut {s d countS countN : Nat} {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (hEdges : G.edgeFinset.card = 26) (v : Fin 12) (hRoot : G.degree v = d) (hOrder : 12 = s + d + 1)
    (hMin : ∀ x, d ≤ G.degree x)
    {rowsS rowsN : Array (Array Nat)} {goodS goodN : List Nat}
    (hCoverS : SideAtlas s countS rowsS goodS) (hCoverN : SideAtlas d countN rowsN goodN)
    (hChecked : ResidualTwelveExactCutsCovered s d countS countN rowsS rowsN goodS goodN) :
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (G ≃g B) := by
  obtain ⟨iS, iN, hSGood, hNGood, eS₀, eN₀, hOut, hIn⟩ :=
    residual_root_atlas_labels hG hGc v hRoot hOrder rowsS rowsN goodS goodN hCoverS hCoverN
  let eS := atlasSideEmbedding eS₀
  let eN := atlasSideEmbedding eN₀
  let outside := rowsS[iS.val]?.getD #[]
  let neighbors := rowsN[iN.val]?.getD #[]
  let masks (i : Nat) := rootMaskCode (residualRootLabeledSelection G eS eN i)
  have hS : univ.map eS = Gᶜ.neighborFinset v := map_atlasSideEmbedding eS₀
  have hN : univ.map eN = G.neighborFinset v := map_atlasSideEmbedding eN₀
  obtain ⟨hCut, hWidths⟩ := residual_root_physical_model_and_width hG hGc v outside neighbors
    eS eN hS hN hOut hIn hMin hEdges.le
  have hExact : ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum =
      residualRootEdgeBudget s d outside neighbors 26 := by
    have hSedge := (residual_root_side_iso G _ eS hS (atlasGraphOfRows outside)ᶜ hOut).card_edgeFinset_eq
    have hNedge := (residual_root_side_iso G _ eN hN (atlasGraphOfRows neighbors) hIn).card_edgeFinset_eq
    have hPart := residual_root_edge_partition G v
    dsimp only at hPart
    have hSum := residual_root_labeled_cross_sum v eS eN hS hN
    unfold residualRootEdgeBudget
    simp only [masks, residual_root_mask_code_card]
    rw [hSum, hSedge, hNedge]
    omega
  let H := residualRootGraph s d outside neighbors masks
  let iso : H ≃g G := residual_root_graph_iso G v outside neighbors eS eN hS hN hOut hIn
  have hSmall (i : ResidualRootLabel s d) : d ≤ H.degree i := by
    rw [← residual_root_iso_degree iso]
    exact hMin _
  have hInd : Hᶜ.CliqueFree 4 := hGc.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  obtain ⟨B, hB, ⟨relabel⟩⟩ := hChecked iS iN hSGood hNGood masks hCut hWidths hExact hSmall hInd
  exact ⟨B, hB, ⟨iso.symm.trans relabel⟩⟩

open Classical in
/-- Exact root-side coverage for degrees three and four yields the ambient
twelve-vertex atlas theorem at 26 edges. -/
theorem residual_twelve_exact_atlas_of_checked_cuts {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hEdges : G.edgeFinset.card = 26)
    (hThree : ResidualTwelveExactCutsCovered 8 3 410 3 atlasLevel8Rows atlasLevel3Rows
      residualAtlasGood8 allAtlasThree)
    (hFour : ResidualTwelveExactCutsCovered 7 4 107 7 atlasLevel7Rows atlasLevel4Rows
      residualAtlasGood7 residualAtlasGood4) :
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (G ≃g B) := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 12)) (fun x => G.degree x) univ_nonempty
  have hMin (x : Fin 12) : G.degree v ≤ G.degree x := hv x (mem_univ x)
  have hLower : 3 ≤ G.degree v := residual_degree_at_least_order_sub_nine hG hGc v
  have hTotal := sum_le_sum (s := (univ : Finset (Fin 12))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges, hEdges] at hTotal
  have hUpper : G.degree v ≤ 4 := by omega
  interval_cases hd : G.degree v
  · exact tight_twelve_root_atlas_cut hG hGc hEdges v hd (by decide)
      (fun x => by simpa only [hd] using hMin x) residual_atlas_cover_8 coverAtlasThree hThree
  · exact tight_twelve_root_atlas_cut hG hGc hEdges v hd (by decide)
      (fun x => by simpa only [hd] using hMin x) residual_atlas_cover_7 residual_atlas_cover_4 hFour

end Erdos151.Order67
