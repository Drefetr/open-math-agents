import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth24TightD6Certificates
import Order67TriangleFreeAtlasEightComplete
import Order67FourFiveTwentyFourTight104D6Block0
import Order67FourFiveTwentyFourTight104D6Block16
import Order67FourFiveTwentyFourTight104D6Block32
import Order67ResidualSixteenCheckedCached
import Order67ResidualDensityTwelveFourRootProjection
import Order67FourFourSeventeenRegular

/-! Necessary degree-six root conditions at the order-24 104-edge cap. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem d6_obstruction_at_104 (i : Fin 38) :
    let n := atlasLevel6Rows[i.val]?.getD #[]
    i.val = 3 ∨ ∃ o, fourFiveWidthObstructionCheck 17 6
      (fourFiveRootWidthBudget 6 68 104 n) n o = true := by
  by_cases h16 : i.val < 16
  · let j : Fin 16 := ⟨i.val, h16⟩
    by_cases h3 : i.val = 3
    · exact Or.inl h3
    · have hj : j.val = i.val := rfl
      refine Or.inr ⟨width24Obstructions_6_0[j.val]?.getD (.independent ∅), ?_⟩
      simpa [hj] using d6_width24_checks_104_0 j (by simpa [j] using h3)
  by_cases h32 : i.val < 32
  · let j : Fin 16 := ⟨i.val - 16, by omega⟩
    have hj : 16 + j.val = i.val := by dsimp [j]; omega
    refine Or.inr ⟨width24Obstructions_6_16[j.val]?.getD (.independent ∅), ?_⟩
    simpa only [hj] using d6_width24_checks_104_16 j
  let j : Fin 6 := ⟨i.val - 32, by omega⟩
  have hj : 32 + j.val = i.val := by dsimp [j]; omega
  refine Or.inr ⟨width24Obstructions_6_32[j.val]?.getD (.independent ∅), ?_⟩
  simpa only [hj] using d6_width24_checks_104_32 j

private theorem d6_exceptional_link_degree_104 (i : Fin 6) :
    residualRootNeighborDegree 6 #[0, 0, 8, 4, 32, 16] i.val =
      if i.val < 2 then 0 else 1 := by
  fin_cases i <;> decide

private theorem d6_exceptional_link_edges_104 :
    (atlasGraphOfRows (n := 6) #[0, 0, 8, 4, 32, 16]).edgeFinset.card = 2 := by
  decide

private theorem d6_exceptional_lower_sum_104 :
    (∑ i : Fin 6, if i.val < 2 then 5 else 4) = 26 := by
  decide

private theorem twentyfour_exterior17_edges_eq68 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (v : Fin 24) (hSide : (Gᶜ.neighborFinset v).card = 17) :
    (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card = 68 ∧
    ∀ z ∈ Gᶜ.neighborFinset v,
      ((Gᶜ.neighborFinset v).filter (G.Adj z)).card = 8 := by
  let S := Gᶜ.neighborFinset v
  let e : Fin 17 ≃ S :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hSide)).symm
  let f : Fin 17 ↪ Fin 24 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := (G.induce (S : Set (Fin 24))).comap e.toEmbedding
  let emb : B ↪g G := SimpleGraph.Embedding.comap f G
  let embc : Bᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv emb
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
    exact (Gᶜ.mem_neighborFinset v (f i)).mp (by simpa [f] using (e i).property)
  have hDegree (i : Fin 17) : B.degree i = 8 :=
    four_four_seventeen_degree_eq_eight hB hBc i
  have hSum := B.sum_degrees_eq_twice_card_edges
  simp only [hDegree, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hSum
  have hIso : B ≃g G.induce (S : Set (Fin 24)) := Iso.comap e _
  have hBedge : B.edgeFinset.card = 68 := by omega
  have hEdge : (G.induce (S : Set (Fin 24))).edgeFinset.card = 68 := by
    rw [← hIso.card_edgeFinset_eq]
    exact hBedge
  refine ⟨hEdge, ?_⟩
  intro z hz
  let i := hIso.symm ⟨z, hz⟩
  have hd := hIso.degree_eq i
  rw [hIso.apply_symm_apply, induced_degree_eq_card_filter] at hd
  exact hd.trans (hDegree i)

/-- If a minimum-degree-six vertex is chosen, its 17-vertex exterior has at
least 68 edges, its root-neighbor link is the two-edge matching at atlas index
3, and the six crossing widths have at most two units of slack. -/
theorem twentyfour_d6_root_profile_at_104 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 104) (hMin : ∀ x, 6 ≤ G.degree x)
    (v : Fin 24) (hv : G.degree v = 6) :
    ∃ eN : Fin 6 ↪ Fin 24, ∃ w : Fin 6 → Nat,
      univ.map eN = G.neighborFinset v ∧
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card = 68 ∧
      (∀ z ∈ Gᶜ.neighborFinset v,
        ((Gᶜ.neighborFinset v).filter (G.Adj z)).card = 8) ∧
      (G.induce (G.neighborFinset v : Set (Fin 24))).edgeFinset.card = 2 ∧
      (∀ j k, G.Adj (eN j) (eN k) ↔
        (atlasGraphOfRows (n := 6) #[0, 0, 8, 4, 32, 16]).Adj j k) ∧
      (∀ j, G.degree (eN j) = 1 + residualRootNeighborDegree 6
        #[0, 0, 8, 4, 32, 16] j.val + w j) ∧
      (∀ j, (if j.val < 2 then 5 else 4) ≤ w j) ∧
      (∑ j : Fin 6, w j) ≤ 28 ∧ (∑ j : Fin 6, w j) - 26 ≤ 2 := by
  have hSide : (Gᶜ.neighborFinset v).card = 17 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have ⟨hFarExact, hFarDegree⟩ := twentyfour_exterior17_edges_eq68 hG hGc v hSide
  have hFloor : 68 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card := by
    omega
  obtain ⟨i, eN, w, hN, hNear, hDegrees, hAdj, hModel⟩ :=
    four_five_root_width_labeled_atlas hG hGc v hv hMin hSide hFloor hEdges
      atlasLevel6Rows atlasEightCover6
  have hCase := d6_obstruction_at_104 i
  dsimp only at hCase
  rcases hCase with hi | ⟨o, ho⟩
  · have hRows : atlasLevel6Rows[i.val]?.getD #[] = #[0, 0, 8, 4, 32, 16] := by
      rw [hi]
      decide
    have hBudget : fourFiveRootWidthBudget 6 68 104 #[0, 0, 8, 4, 32, 16] = 28 := by
      decide
    have hModel' : FourFiveRootWidthModel 17 6 28 #[0, 0, 8, 4, 32, 16] w := by
      simpa [hRows, hBudget] using hModel
    have hLow (j : Fin 6) : (if j.val < 2 then 5 else 4) ≤ w j := by
      have h := hModel'.rowLower j
      have hDegLink := d6_exceptional_link_degree_104 j
      rw [hDegLink] at h
      by_cases hj : j.val < 2 <;> simp [hj] at h ⊢ <;> omega
    have hSlack : (∑ j : Fin 6, w j) - 26 ≤ 2 := by
      have hLower := sum_le_sum (s := (univ : Finset (Fin 6))) (fun j _ => hLow j)
      rw [d6_exceptional_lower_sum_104] at hLower
      have hUpper := hModel'.total
      omega
    refine ⟨eN, w, hN, hFarExact, hFarDegree, ?_, ?_, ?_, hLow,
      ⟨hModel'.total, hSlack⟩⟩
    · calc
        (G.induce (G.neighborFinset v : Set (Fin 24))).edgeFinset.card =
            (atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[])).edgeFinset.card := hNear
        _ = 2 := by rw [hRows]; exact d6_exceptional_link_edges_104
    · intro j k
      have hA := hAdj j k
      rw [hRows] at hA
      exact hA
    · intro j
      have hD := hDegrees j
      rw [hRows] at hD
      exact hD
  · exact (four_five_width_obstruction_excludes hModel o ho).elim

/-- The 17-vertex exterior's excess above 68 and the crossing widths' excess
above their degree-six minima add to at most two. -/
theorem twentyfour_d6_root_exterior_cross_budget_at_104 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hEdges : G.edgeFinset.card ≤ 104) (hMin : ∀ x, 6 ≤ G.degree x)
    (v : Fin 24) (hv : G.degree v = 6) :
    ∃ eN : Fin 6 ↪ Fin 24, ∃ w : Fin 6 → Nat,
      univ.map eN = G.neighborFinset v ∧
      68 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card ∧
      (∀ j, (if j.val < 2 then 5 else 4) ≤ w j) ∧
      (∑ j : Fin 6, w j) ≤ 28 ∧
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card - 68 +
        ((∑ j : Fin 6, w j) - 26) ≤ 2 := by
  obtain ⟨eN, w, hN, hFarExact, _, hLink, hAdj, hDegrees, hLow, hUpper, _⟩ :=
    twentyfour_d6_root_profile_at_104 hG hGc hEdges hMin v hv
  have hSide : (Gᶜ.neighborFinset v).card = 17 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  let eS₀ : Fin 17 ≃ Gᶜ.neighborFinset v :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hSide)).symm
  let eS : Fin 17 ↪ Fin 24 := eS₀.toEmbedding.trans (Function.Embedding.subtype _)
  have hS : univ.map eS = Gᶜ.neighborFinset v := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, _, rfl⟩ := mem_map.mp hz
      exact (eS₀ i).property
    · intro hz
      obtain ⟨i, hi⟩ := eS₀.surjective ⟨z, hz⟩
      exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  have hSel (j : Fin 6) : w j =
      (residualRootLabeledSelection G eS eN j.val).card := by
    have hSplit := residual_root_labeled_degree_split v #[0, 0, 8, 4, 32, 16]
      eS eN hS hN hAdj j
    rw [hDegrees j] at hSplit
    omega
  have hCross := residual_root_labeled_cross_sum v eS eN hS hN
  rw [residual_range_sum] at hCross
  have hCrossEq : (∑ j : Fin 6, w j) =
      ∑ x ∈ G.neighborFinset v,
        ((Gᶜ.neighborFinset v).filter (G.Adj x)).card := by
    calc
      _ = ∑ j : Fin 6, (residualRootLabeledSelection G eS eN j.val).card :=
        sum_congr rfl (fun j _ => hSel j)
      _ = _ := hCross
  have hPart := residual_root_edge_partition (G := G) v
  change G.edgeFinset.card = G.degree v +
      (G.induce (G.neighborFinset v : Set (Fin 24))).edgeFinset.card +
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card +
      ∑ x ∈ G.neighborFinset v,
        ((Gᶜ.neighborFinset v).filter (G.Adj x)).card at hPart
  rw [hv, hLink, ← hCrossEq] at hPart
  have hWLower : 26 ≤ ∑ j : Fin 6, w j := by
    calc
      26 = ∑ j : Fin 6, if j.val < 2 then 5 else 4 := d6_exceptional_lower_sum_104.symm
      _ ≤ _ := sum_le_sum (s := (univ : Finset (Fin 6))) (fun j _ => hLow j)
  have hFarLower : 68 ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card := by
    omega
  refine ⟨eN, w, hN, hFarLower, hLow, ?_, ?_⟩
  · exact hUpper
  · omega

end Erdos151.Order67
