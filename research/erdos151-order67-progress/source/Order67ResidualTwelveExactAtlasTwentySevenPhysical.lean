import Order67ResidualTwelveExactAtlasWitness
import Order67ResidualRootColumnDegrees
import Order67ResidualRootAtlasLabels
import Order67ResidualRootTripleWidths
import Order67TenResidueRootedDegreeThree

/-! Reflect a twelve-vertex, 27-edge `(4,4)` graph into its rooted side atlas. -/

namespace Erdos151.Order67

open Finset SimpleGraph TenResidueRooted

/-- Exact-width coverage for one pair of rooted side graphs. -/
abbrev ResidualTwelveTwentySevenPairCovered (s d : Nat) (outside neighbors : Array Nat)
    (catalogue : List (Array Nat)) : Prop :=
  ∀ masks : Nat → Nat,
    let budget := residualRootEdgeBudget s d outside neighbors 27
    let H := residualRootGraph s d outside neighbors masks
    ResidualRootCutModel s d outside neighbors budget masks →
    ResidualRootPairWidthBound s d neighbors masks →
    ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum = budget →
    ResidualRootTripleColumns s d neighbors masks →
    (∀ j : Fin s, d ≤ residualRootColumnDegree s d outside masks j.val) →
    (∀ x, d ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs catalogue, Nonempty (H ≃g B)

/-- Coverage for all permitted indices of the two triangle-free side atlases. -/
abbrev ResidualTwelveTwentySevenCutsCovered (s d countS countN : Nat) (rowsS rowsN : Array (Array Nat))
    (goodS goodN : List Nat) (catalogue : List (Array Nat)) : Prop :=
  ∀ (iS : Fin countS) (iN : Fin countN), iS.val ∈ goodS → iN.val ∈ goodN →
    ResidualTwelveTwentySevenPairCovered s d (rowsS[iS.val]?.getD #[]) (rowsN[iN.val]?.getD #[]) catalogue

/-- Coverage for one exact width profile, with the physical column tests retained. -/
abbrev ResidualTwelveTwentySevenProfileCovered (s d : Nat) (outside neighbors : Array Nat)
    (widths : List Nat) (catalogue : List (Array Nat)) : Prop :=
  ∀ {budget : Nat} {masks : Nat → Nat},
    ResidualRootCutModel s d outside neighbors budget masks →
    (List.range d).map (fun i => residualRootMaskCard s (masks i)) = widths →
    ResidualRootTripleColumns s d neighbors masks →
    (∀ j : Fin s, d ≤ residualRootColumnDegree s d outside masks j.val) →
    let H := residualRootGraph s d outside neighbors masks
    (∀ x, d ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs catalogue, Nonempty (H ≃g B)

theorem residual_twelve_twenty_seven_pair_of_profiles {s d : Nat} {outside neighbors : Array Nat}
    {profiles : List (List Nat)} {catalogue : List (Array Nat)}
    (hProfiles : exactWidths s d neighbors (residualRootEdgeBudget s d outside neighbors 27) = profiles)
    (hCovered : ∀ w ∈ profiles, ResidualTwelveTwentySevenProfileCovered s d outside neighbors w catalogue) :
    ResidualTwelveTwentySevenPairCovered s d outside neighbors catalogue := by
  intro masks
  dsimp only
  intro model hPair hExact
  let widths := (List.range d).map fun i => residualRootMaskCard s (masks i)
  have hMem : widths ∈ exactWidths s d neighbors (residualRootEdgeBudget s d outside neighbors 27) := by
    apply List.mem_filter.mpr
    exact ⟨residual_root_model_widths_mem model hPair, by simp [widths, hExact]⟩
  rw [hProfiles] at hMem
  exact hCovered widths hMem model rfl

private def embedTwentySevenSide {k : Nat} {P : Finset (Fin 12)} (e : Fin k ≃ P) : Fin k ↪ Fin 12 :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

private theorem map_embedTwentySevenSide {k : Nat} {P : Finset (Fin 12)} (e : Fin k ≃ P) :
    univ.map (embedTwentySevenSide e) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

open Classical in
private theorem tight_twelve_twenty_seven_root_cut {s d countS countN : Nat}
    {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    (hEdges : G.edgeFinset.card = 27) (v : Fin 12) (hRoot : G.degree v = d) (hOrder : 12 = s + d + 1)
    (hMin : ∀ x, d ≤ G.degree x)
    {rowsS rowsN : Array (Array Nat)} {goodS goodN : List Nat} {catalogue : List (Array Nat)}
    (hCoverS : SideAtlas s countS rowsS goodS) (hCoverN : SideAtlas d countN rowsN goodN)
    (hChecked : ResidualTwelveTwentySevenCutsCovered s d countS countN rowsS rowsN goodS goodN catalogue) :
    ∃ B ∈ residualTwelveAtlasGraphs catalogue, Nonempty (G ≃g B) := by
  obtain ⟨iS, iN, hSGood, hNGood, eS₀, eN₀, hOut, hIn⟩ :=
    residual_root_atlas_labels hG hGc v hRoot hOrder rowsS rowsN goodS goodN hCoverS hCoverN
  let eS := embedTwentySevenSide eS₀
  let eN := embedTwentySevenSide eN₀
  let outside := rowsS[iS.val]?.getD #[]
  let neighbors := rowsN[iN.val]?.getD #[]
  let masks (i : Nat) := rootMaskCode (residualRootLabeledSelection G eS eN i)
  have hS : univ.map eS = Gᶜ.neighborFinset v := map_embedTwentySevenSide eS₀
  have hN : univ.map eN = G.neighborFinset v := map_embedTwentySevenSide eN₀
  obtain ⟨hCut, hWidths⟩ := residual_root_physical_model_and_width hG hGc v outside neighbors
    eS eN hS hN hOut hIn hMin hEdges.le
  have hExact : ((List.range d).map fun i => residualRootMaskCard s (masks i)).sum =
      residualRootEdgeBudget s d outside neighbors 27 := by
    have hSedge := (residual_root_side_iso G _ eS hS (atlasGraphOfRows outside)ᶜ hOut).card_edgeFinset_eq
    have hNedge := (residual_root_side_iso G _ eN hN (atlasGraphOfRows neighbors) hIn).card_edgeFinset_eq
    have hPart := residual_root_edge_partition G v
    dsimp only at hPart
    have hSum := residual_root_labeled_cross_sum v eS eN hS hN
    unfold residualRootEdgeBudget
    simp only [masks, residual_root_mask_code_card]
    rw [hSum, hSedge, hNedge]
    omega
  have hColDegree (j : Fin s) : d ≤ residualRootColumnDegree s d outside masks j.val := by
    rw [← residual_root_labeled_column_degree v outside eS eN hS hN hOut j]
    exact hMin _
  let H := residualRootGraph s d outside neighbors masks
  let iso : H ≃g G := residual_root_graph_iso G v outside neighbors eS eN hS hN hOut hIn
  have hSmall (i : ResidualRootLabel s d) : d ≤ H.degree i := by
    rw [← residual_root_iso_degree iso]
    exact hMin _
  have hInd : Hᶜ.CliqueFree 4 := hGc.comap (SimpleGraph.Embedding.complEquiv iso.toEmbedding).isContained
  obtain ⟨B, hB, ⟨relabel⟩⟩ := hChecked iS iN hSGood hNGood masks hCut hWidths hExact
    (residual_root_labeled_independent_triple_cover hGc neighbors eS eN hS hN hIn) hColDegree hSmall hInd
  exact ⟨B, hB, ⟨iso.symm.trans relabel⟩⟩

open Classical in
/-- Checked coverage of the degree-three and degree-four root cuts suffices for the physical atlas. -/
theorem residual_twelve_twenty_seven_atlas_of_checked_cuts {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hEdges : G.edgeFinset.card = 27)
    {catalogue : List (Array Nat)}
    (hThree : ResidualTwelveTwentySevenCutsCovered 8 3 410 3 atlasLevel8Rows atlasLevel3Rows
      residualAtlasGood8 allAtlasThree catalogue)
    (hFour : ResidualTwelveTwentySevenCutsCovered 7 4 107 7 atlasLevel7Rows atlasLevel4Rows
      residualAtlasGood7 residualAtlasGood4 catalogue) :
    ∃ B ∈ residualTwelveAtlasGraphs catalogue, Nonempty (G ≃g B) := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 12)) (fun x => G.degree x) univ_nonempty
  have hMin (x : Fin 12) : G.degree v ≤ G.degree x := hv x (mem_univ _)
  have hLower : 3 ≤ G.degree v := residual_degree_at_least_order_sub_nine hG hGc v
  have hTotal := sum_le_sum (s := (univ : Finset (Fin 12))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges, hEdges] at hTotal
  have hUpper : G.degree v ≤ 4 := by omega
  interval_cases hd : G.degree v
  · exact tight_twelve_twenty_seven_root_cut hG hGc hEdges v hd (by decide)
      (fun x => by simpa only [hd] using hMin x) residual_atlas_cover_8 coverAtlasThree hThree
  · exact tight_twelve_twenty_seven_root_cut hG hGc hEdges v hd (by decide)
      (fun x => by simpa only [hd] using hMin x) residual_atlas_cover_7 residual_atlas_cover_4 hFour

end Erdos151.Order67
