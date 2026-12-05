import Order67FourFiveEighteenEdge49Root
import Order67FourFiveWidthVectors
import Order67ResidualTwelveExactAtlas

/-! Exact rooted cuts with a 26-edge exterior in the 49-edge order-eighteen case. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Label a root exterior using a checked catalogue for its order and edge count. -/
theorem four_five_exterior_labeling_of_atlas {n s size : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n)
    (hCard : (Gᶜ.neighborFinset v).card = s)
    (hEdges : (G.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card = size)
    (catalogue : List (Array Nat))
    (hAtlas : ∀ (B : SimpleGraph (Fin s)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      B.edgeFinset.card = size → ∃ rows ∈ catalogue, Nonempty (B ≃g atlasGraphOfRows (n := s) rows)) :
    ∃ rows ∈ catalogue, ∃ eS : Fin s ↪ Fin n,
      univ.map eS = Gᶜ.neighborFinset v ∧
      ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows rows).Adj i j := by
  let S := Gᶜ.neighborFinset v
  let e : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hCard)).symm
  let f : Fin s ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := (G.induce (S : Set (Fin n))).comap e
  let emb : B ↪g G := Embedding.comap f G
  let embc : Bᶜ ↪g Gᶜ := Embedding.complEquiv emb
  have hB : B.CliqueFree 4 := hG.comap emb.isContained
  have hBc : Bᶜ.CliqueFree 4 := by
    intro U hU
    have hMap : Gᶜ.IsNClique 4 (U.map f) := by
      refine ⟨?_, by rw [card_map, hU.2]⟩
      intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact embc.map_rel_iff.mpr (hU.1 hi hj (fun h => hne (congrArg f h)))
    apply hGc _ (hMap.insert (a := v) ?_)
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (Gᶜ.mem_neighborFinset _ _).mp (e i).property
  have hIso : B ≃g G.induce (S : Set (Fin n)) := Iso.comap e _
  obtain ⟨rows, hRows, ⟨relabel⟩⟩ := hAtlas B hB hBc (hIso.card_edgeFinset_eq.trans hEdges)
  let eS := relabel.symm.toEquiv.toEmbedding.trans f
  refine ⟨rows, hRows, eS, ?_, fun i j => relabel.symm.map_rel_iff⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e (relabel.symm i)).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    refine mem_map.mpr ⟨relabel i, mem_univ _, ?_⟩
    simpa [eS, f] using congrArg Subtype.val hi

/-- The exact crossing widths for a five-vertex root link and a 26-edge exterior. -/
def eighteenEdge49Far26Widths (neighbors : Array Nat) : List (Fin 5 → Nat) :=
  let budget := fourFiveRootWidthBudget 5 26 49 neighbors
  (fourFiveWidthVectors 12 5 budget neighbors).filter fun w => decide ((∑ i, w i) = budget)

private theorem eighteen_edge49_dense_link_has_no_widths (index : Fin 14) :
    let near := atlasLevel5Rows[index.val]?.getD #[]
    6 ≤ (atlasGraphOfRows (n := 5) near).edgeFinset.card → eighteenEdge49Far26Widths near = [] := by
  revert index
  decide +kernel

open Classical in
/-- From a selected degree-five root with a 26-edge exterior, obtain the labeled
root link, the checked exterior, and an exact crossing-width vector. -/
theorem eighteen_edge49_far26_labeled_root {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) (v : Fin 18) (hv : G.degree v = 5)
    (hExcess : 27 ≤ ∑ y ∈ G.neighborFinset v, G.degree y)
    (hFar26 : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 26) :
    ∃ (index : Fin 14) (far : Array Nat) (eN : Fin 5 ↪ Fin 18) (eS : Fin 12 ↪ Fin 18),
      let near := atlasLevel5Rows[index.val]?.getD #[]
      far ∈ residualTwelveExactAtlasRows ∧
      univ.map eN = G.neighborFinset v ∧ univ.map eS = Gᶜ.neighborFinset v ∧
      (∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows near).Adj i j) ∧
      (∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j) ∧
      (4 ≤ (atlasGraphOfRows (n := 5) near).edgeFinset.card ∧
        (atlasGraphOfRows (n := 5) near).edgeFinset.card ≤ 5) ∧
      (fun i : Fin 5 => (residualRootLabeledSelection G eS eN i.val).card) ∈ eighteenEdge49Far26Widths near := by
  have hSide : (Gᶜ.neighborFinset v).card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  obtain ⟨index, eN, _, hN, hNearEdges, _, hNear, _⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hv hMin hSide hFar26.ge hEdges.le atlasLevel5Rows atlasEightCover5
  let near := atlasLevel5Rows[index.val]?.getD #[]
  obtain ⟨far, hFar, eS, hS, hOutside⟩ :=
    four_five_exterior_labeling_of_atlas hG hGc v hSide hFar26 residualTwelveExactAtlasRows (by
      intro B _ hB hBc hE
      obtain ⟨target, ht, hi⟩ := residual_twelve_exact_atlas hB hBc hE
      obtain ⟨rows, hr, rfl⟩ := List.mem_map.mp ht
      exact ⟨rows, hr, hi⟩)
  have hPart := residual_root_edge_partition G v
  have hDegreeSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  dsimp only at hPart hDegreeSum
  rw [G.card_neighborFinset_eq_degree, hv] at hDegreeSum
  have hNearLower : 4 ≤ (atlasGraphOfRows (n := 5) near).edgeFinset.card := by
    change _ = (atlasGraphOfRows (n := 5) near).edgeFinset.card at hNearEdges
    omega
  let budget := fourFiveRootWidthBudget 5 26 49 near
  have hBudget : (∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card) = budget := by
    unfold budget fourFiveRootWidthBudget
    change _ = (atlasGraphOfRows (n := 5) near).edgeFinset.card at hNearEdges
    omega
  have hModel := four_five_root_labeled_width_model hG hGc v near eS eN hS hN hNear hMin hBudget.le
  have hWidths : (fun i : Fin 5 => (residualRootLabeledSelection G eS eN i.val).card) ∈
      eighteenEdge49Far26Widths near := by
    apply List.mem_filter.mpr
    refine ⟨four_five_width_vectors_complete hModel, decide_eq_true ?_⟩
    exact ((residual_range_sum 5 (fun i => (residualRootLabeledSelection G eS eN i).card)).symm.trans
      (residual_root_labeled_cross_sum v eS eN hS hN)).trans hBudget
  have hNearUpper : (atlasGraphOfRows (n := 5) near).edgeFinset.card ≤ 5 := by
    by_contra! hTooDense
    rw [eighteen_edge49_dense_link_has_no_widths index hTooDense] at hWidths
    exact List.not_mem_nil hWidths
  exact ⟨index, far, eN, eS, hFar, hN, hS, hNear, hOutside, ⟨hNearLower, hNearUpper⟩, hWidths⟩

end Erdos151.Order67
