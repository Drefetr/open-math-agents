import Order67FourFiveWidthDual

/-! Graph-level use of checked width obstructions on a minimum-degree cut. -/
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

theorem four_four_sixteen_coarse_floor {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 56 ≤ G.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset (Fin 16))) (fun x _ => residual_degree_at_least_order_sub_nine hG hGc x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h
  omega

theorem four_four_seventeen_coarse_floor {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 68 ≤ G.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset (Fin 17))) (fun x _ => residual_degree_at_least_order_sub_nine hG hGc x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h
  omega

open Classical in
theorem four_five_root_width_labeled_atlas {n s d count floor limit : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    (hGc : Gᶜ.CliqueFree 5) (v : Fin n) (hDeg : G.degree v = d) (hMin : ∀ x, d ≤ G.degree x)
    (hSide : (Gᶜ.neighborFinset v).card = s)
    (hSideEdges : floor ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card)
    (hLimit : G.edgeFinset.card ≤ limit) (rows : Array (Array Nat))
    (hAtlas : ∀ B : SimpleGraph (Fin d), AtlasTriangleFree B →
      ∃ Q, Q ∈ atlasGraphList (n := d) (m := count) rows ∧ Nonempty (B ≃g Q)) :
    ∃ (i : Fin count) (eN : Fin d ↪ Fin n) (w : Fin d → Nat),
      let neighbors := rows[i.val]?.getD #[]
      univ.map eN = G.neighborFinset v ∧
      (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card =
        (atlasGraphOfRows (n := d) neighbors).edgeFinset.card ∧
      (∀ j, G.degree (eN j) = 1 + residualRootNeighborDegree d neighbors j.val + w j) ∧
      (∀ j k, G.Adj (eN j) (eN k) ↔ (atlasGraphOfRows neighbors).Adj j k) ∧
      FourFiveRootWidthModel s d (fourFiveRootWidthBudget d floor limit neighbors) neighbors w := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  let e : Fin d ≃ N := (Fintype.equivFinOfCardEq (by
    simpa only [N, Fintype.card_coe, G.card_neighborFinset_eq_degree] using hDeg)).symm
  let B := G.comap (sideEmbedding e)
  have he (i : Fin d) : G.Adj v (sideEmbedding e i) :=
    (G.mem_neighborFinset _ _).mp (e i).property
  have hTri : AtlasTriangleFree B := by
    intro i j k hij hjk hki
    exact residual_neighbor_triple_triangle_free hG (he i) (he j) (he k) ⟨hij, hki.symm, hjk⟩
  obtain ⟨Q, hQ, ⟨iso⟩⟩ := hAtlas B hTri
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
  let neighbors := rows[i.val]?.getD #[]
  let eN := sideEmbedding (iso.symm.toEquiv.trans e)
  let eS₀ : Fin s ≃ S :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hSide)).symm
  let eS := sideEmbedding eS₀
  have hN : univ.map eN = N := map_sideEmbedding _
  have hS : univ.map eS = S := map_sideEmbedding _
  have hIn (a b : Fin d) : G.Adj (eN a) (eN b) ↔ (atlasGraphOfRows neighbors).Adj a b :=
    iso.symm.map_rel_iff
  have hNearEdges := (residual_root_side_iso G N eN hN (atlasGraphOfRows neighbors) hIn).card_edgeFinset_eq
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + (G.induce (N : Set (Fin n))).edgeFinset.card +
    (G.induce (S : Set (Fin n))).edgeFinset.card + ∑ x ∈ N, (S.filter (G.Adj x)).card at hPart
  have hBudget : (∑ x ∈ N, (S.filter (G.Adj x)).card) ≤ fourFiveRootWidthBudget d floor limit neighbors := by
    unfold fourFiveRootWidthBudget
    rw [hNearEdges]
    change floor ≤ (G.induce (S : Set (Fin n))).edgeFinset.card at hSideEdges
    omega
  have hModel := four_five_root_labeled_width_model hG hGc v neighbors eS eN hS hN hIn hMin hBudget
  exact ⟨i, eN, _, hN, hNearEdges.symm, residual_root_labeled_degree_split v neighbors eS eN hS hN hIn, hIn, hModel⟩

open Classical in
theorem four_five_root_width_atlas {n s d count floor limit : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    (hGc : Gᶜ.CliqueFree 5) (v : Fin n) (hDeg : G.degree v = d) (hMin : ∀ x, d ≤ G.degree x)
    (hSide : (Gᶜ.neighborFinset v).card = s)
    (hSideEdges : floor ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card)
    (hLimit : G.edgeFinset.card ≤ limit) (rows : Array (Array Nat))
    (hAtlas : ∀ B : SimpleGraph (Fin d), AtlasTriangleFree B →
      ∃ Q, Q ∈ atlasGraphList (n := d) (m := count) rows ∧ Nonempty (B ≃g Q)) :
    ∃ (i : Fin count) (eN : Fin d ↪ Fin n) (w : Fin d → Nat),
      let neighbors := rows[i.val]?.getD #[]
      univ.map eN = G.neighborFinset v ∧
      (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card =
        (atlasGraphOfRows (n := d) neighbors).edgeFinset.card ∧
      (∀ j, G.degree (eN j) = 1 + residualRootNeighborDegree d neighbors j.val + w j) ∧
      FourFiveRootWidthModel s d (fourFiveRootWidthBudget d floor limit neighbors) neighbors w := by
  obtain ⟨i, eN, w, hN, hNearEdges, hDegrees, _, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hDeg hMin hSide hSideEdges hLimit rows hAtlas
  exact ⟨i, eN, w, hN, hNearEdges, hDegrees, hModel⟩

open Classical in
theorem four_five_root_width_budget_impossible {n s d count floor limit : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    (hGc : Gᶜ.CliqueFree 5) (v : Fin n) (hDeg : G.degree v = d) (hMin : ∀ x, d ≤ G.degree x)
    (hSide : (Gᶜ.neighborFinset v).card = s)
    (hSideEdges : floor ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card)
    (hLimit : G.edgeFinset.card ≤ limit) (rows : Array (Array Nat))
    (hAtlas : ∀ B : SimpleGraph (Fin d), AtlasTriangleFree B →
      ∃ Q, Q ∈ atlasGraphList (n := d) (m := count) rows ∧ Nonempty (B ≃g Q))
    (hChecks : ∀ i : Fin count, let neighbors := rows[i.val]?.getD #[]
      ∃ obstruction, fourFiveWidthObstructionCheck s d
        (fourFiveRootWidthBudget d floor limit neighbors) neighbors obstruction = true) : False := by
  obtain ⟨i, _, _, _, _, _, hModel⟩ :=
    four_five_root_width_atlas hG hGc v hDeg hMin hSide hSideEdges hLimit rows hAtlas
  obtain ⟨obstruction, hChecked⟩ := hChecks i
  exact four_five_width_obstruction_excludes hModel obstruction hChecked

end Erdos151.Order67
