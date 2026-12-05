import Order67FourFiveSeventeenTriangleFreeTwelvePhysical
import Order67FourFiveSeventeenTriangleFreeTwelveWidths
import Order67ResidualDensityTwelveFourRootProjection
import Order67TriangleFreeAtlasEightComplete

/-! Label both sides of the cut about a triangle-free twelve-set. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def TriangleFreeTwelveLowRowsCovered : Prop :=
  ∀ (B : SimpleGraph (Fin 12)) [DecidableRel B.Adj], B.CliqueFree 3 → Bᶜ.CliqueFree 5 →
    B.edgeFinset.card ≤ 21 → ∃ rows ∈ triangleFreeTwelveLowGraphs, Nonempty (B ≃g atlasGraphOfRows (n := 12) rows)

open Classical in
private theorem seventeen_twelve_embedding_of_iso {n d : Nat} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {B : SimpleGraph (Fin d)} (iso : B ≃g G.induce (S : Set (Fin n))) :
    ∃ e : Fin d ↪ Fin n, univ.map e = S ∧ ∀ i j, G.Adj (e i) (e j) ↔ B.Adj i j := by
  let e := iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  refine ⟨e, ?_, fun _ _ => iso.map_rel_iff⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := mem_map.mp hv
    exact (iso i).property
  · intro hv
    obtain ⟨i, hi⟩ := iso.toEquiv.surjective ⟨v, hv⟩
    exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

private theorem seventeen_twelve_small_near_index (i : Fin 14) :
    1 ≤ (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])).edgeFinset.card →
    (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])).edgeFinset.card ≤ 2 →
    i.val ∈ [1, 2, 3] := by
  revert i
  decide +kernel

open Classical in
private theorem seventeen_twelve_triangle_free_of_edges {G : SimpleGraph (Fin 5)} [DecidableRel G.Adj]
    (hEdges : G.edgeFinset.card ≤ 2) : AtlasTriangleFree G := by
  intro a b c hab hbc hca
  have hBad : ¬ G.CliqueFree 3 := fun h =>
    h _ (is3Clique_iff.mpr ⟨a, b, c, hab, hca.symm, hbc, rfl⟩)
  obtain ⟨copy⟩ := (not_cliqueFree_iff_top_isContained 3).mp hBad
  have hCard := Fintype.card_le_of_injective copy.mapEdgeSet copy.mapEdgeSet.injective
  rw [card_edgeSet, card_edgeSet] at hCard
  have hThree : (completeGraph (Fin 3)).edgeFinset.card = 3 := by decide +kernel
  rw [hThree] at hCard
  omega

open Classical in
theorem seventeen_twelve_physical_cut_labeled (hAtlas : TriangleFreeTwelveLowRowsCovered)
    {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (Q : Finset (Fin 17)) (hQCard : Q.card = 12) (hTri : G.CliqueFreeOn (Q : Set (Fin 17)) 3)
    (hEdges : G.edgeFinset.card ≤ 42) :
    ∃ (far : Array Nat) (i : Fin 14) (eS : Fin 12 ↪ Fin 17) (eN : Fin 5 ↪ Fin 17),
      let near := atlasLevel5Rows[i.val]?.getD #[]
      let w (j : Fin 5) := (residualRootLabeledSelection G eS eN j.val).card
      far ∈ triangleFreeTwelveLowGraphs ∧ i.val ∈ [1, 2, 3] ∧
        (∀ j k, eS k ≠ eN j) ∧
        (∀ j k, G.Adj (eN j) (eN k) ↔ (atlasGraphOfRows near).Adj j k) ∧
        (∀ j k, G.Adj (eS j) (eS k) ↔ (atlasGraphOfRows far).Adj j k) ∧
        (∀ j, 4 ≤ w j) ∧ (atlasGraphOfRows (n := 12) far).edgeFinset.card +
          (atlasGraphOfRows (n := 5) near).edgeFinset.card + ((List.finRange 5).map w).sum ≤ 42 := by
  obtain ⟨hSCard, hSLower, hWidths, hQUpper, hBudget⟩ :=
    seventeen_twelve_physical_cut_input hG hGc Q (subset_univ Q) hQCard hTri hEdges
  let S := (univ : Finset (Fin 17)) \ Q
  let fQ : Fin 12 ≃ Q := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hQCard)).symm
  let BQ := (G.induce (Q : Set (Fin 17))).comap fQ
  let isoQ : BQ ≃g G.induce (Q : Set (Fin 17)) := Iso.comap fQ _
  have hBQ : BQ.CliqueFree 3 := ((cliqueFree_induce_iff G _ 3).mpr hTri).comap isoQ.toEmbedding.isContained
  have hBQc : BQᶜ.CliqueFree 5 := by
    let e := fQ.toEmbedding.trans (Function.Embedding.subtype (· ∈ Q))
    exact hGc.comap (Embedding.complEquiv (Embedding.comap e G)).isContained
  obtain ⟨far, hFar, ⟨atlasQ⟩⟩ := hAtlas BQ hBQ hBQc (isoQ.card_edgeFinset_eq.trans_le hQUpper)
  let isoFar : (atlasGraphOfRows (n := 12) far) ≃g G.induce (Q : Set (Fin 17)) := atlasQ.symm.trans isoQ
  obtain ⟨eS, hS, hOutside⟩ := seventeen_twelve_embedding_of_iso isoFar
  have hQEdges : (atlasGraphOfRows (n := 12) far).edgeFinset.card =
      (G.induce (Q : Set (Fin 17))).edgeFinset.card := isoFar.card_edgeFinset_eq
  have hFarEdges := seventeen_triangle_free_twelve_atlas_edges hFar
  have hWidthSum : 20 ≤ ∑ x ∈ S, (Q.filter (G.Adj x)).card := by
    change S.card = 5 at hSCard
    calc
      20 = ∑ _x ∈ S, 4 := by simp [hSCard]
      _ ≤ ∑ x ∈ S, (Q.filter (G.Adj x)).card := sum_le_sum fun x hx => hWidths x hx
  change (G.induce (Q : Set (Fin 17))).edgeFinset.card +
    (G.induce (S : Set (Fin 17))).edgeFinset.card + ∑ x ∈ S, (Q.filter (G.Adj x)).card ≤ 42 at hBudget
  have hSUpper : (G.induce (S : Set (Fin 17))).edgeFinset.card ≤ 2 := by omega
  let fS : Fin 5 ≃ S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hSCard)).symm
  let BS := (G.induce (S : Set (Fin 17))).comap fS
  let isoS : BS ≃g G.induce (S : Set (Fin 17)) := Iso.comap fS _
  obtain ⟨A, hA, ⟨atlasS⟩⟩ := atlasEightCover5 BS
    (seventeen_twelve_triangle_free_of_edges (isoS.card_edgeFinset_eq.trans_le hSUpper))
  change A ∈ atlasGraphList (n := 5) (m := 14) atlasLevel5Rows at hA
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  let near := atlasLevel5Rows[i.val]?.getD #[]
  let isoNear : (atlasGraphOfRows (n := 5) near) ≃g G.induce (S : Set (Fin 17)) := atlasS.symm.trans isoS
  obtain ⟨eN, hN, hInside⟩ := seventeen_twelve_embedding_of_iso isoNear
  have hNEdges : (atlasGraphOfRows (n := 5) near).edgeFinset.card =
      (G.induce (S : Set (Fin 17))).edgeFinset.card := isoNear.card_edgeFinset_eq
  have hi := seventeen_twelve_small_near_index i (hNEdges.symm ▸ hSLower) (hNEdges.symm ▸ hSUpper)
  have hDis : Disjoint Q S := disjoint_sdiff_self_right
  have hSeparate (j : Fin 5) (k : Fin 12) : eS k ≠ eN j := by
    have hs : eS k ∈ Q := hS ▸ mem_map.mpr ⟨k, mem_univ _, rfl⟩
    have hn : eN j ∈ S := hN ▸ mem_map.mpr ⟨j, mem_univ _, rfl⟩
    intro he
    exact disjoint_left.mp hDis hs (he.symm ▸ hn)
  let w (j : Fin 5) := (residualRootLabeledSelection G eS eN j.val).card
  have hWidth (j : Fin 5) : w j = (Q.filter (G.Adj (eN j))).card := by
    simpa [w, residualRootLabeledSelection, j.isLt] using (residual_labeled_filter_card eS Q hS (eN j)).symm
  have hSum : ((List.finRange 5).map w).sum = ∑ x ∈ S, (Q.filter (G.Adj x)).card := by
    rw [← List.ofFn_eq_map, List.sum_ofFn, ← hN, sum_map]
    exact sum_congr rfl fun j _ => hWidth j
  refine ⟨far, i, eS, eN, hFar, hi, hSeparate, hInside, hOutside, ?_, ?_⟩
  · intro j
    change 4 ≤ w j
    rw [hWidth j]
    have hMember : eN j ∈ S := hN ▸ mem_map.mpr ⟨j, mem_univ _, rfl⟩
    exact hWidths (eN j) hMember
  · rwa [hQEdges, hNEdges, hSum]

end Erdos151.Order67
