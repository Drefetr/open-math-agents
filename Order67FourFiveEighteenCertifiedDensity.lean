import Order67FourFiveEighteenWidthOrbits
import Order67FourFiveDensityEighteen
import Order67ResidualTwelveExactAtlas
import Order67RootedCutPhysical

/-! Graph-to-formula coverage for a 48-edge `(4,5)` graph at order eighteen. -/
namespace Erdos151.Order67

open Finset SimpleGraph Std.Tactic.BVDecide.LRAT

open Classical in
private theorem tight_twelve_exterior_labeling {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin 18)
    (hCard : (Gᶜ.neighborFinset v).card = 12)
    (hEdges : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 26) :
    ∃ rows ∈ residualTwelveExactAtlasRows, ∃ eS : Fin 12 ↪ Fin 18,
      univ.map eS = Gᶜ.neighborFinset v ∧
      ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows rows).Adj i j := by
  let S := Gᶜ.neighborFinset v
  let e : Fin 12 ≃ S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hCard)).symm
  let f : Fin 12 ↪ Fin 18 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := (G.induce (S : Set (Fin 18))).comap e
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
  have hIso : B ≃g G.induce (S : Set (Fin 18)) := Iso.comap e _
  obtain ⟨target, hTarget, ⟨relabel⟩⟩ :=
    residual_twelve_exact_atlas hB hBc (hIso.card_edgeFinset_eq.trans hEdges)
  obtain ⟨rows, hRows, rfl⟩ := List.mem_map.mp hTarget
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

open Classical in
theorem residual_eighteen_edges_ge_49_of_unsat_cuts {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hUnsat : ∀ far ∈ residualTwelveExactAtlasRows, ∀ widths ∈ eighteenCutWidths,
      (eighteenCutFormula far widths).Unsat) : 49 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hFloor := residual_eighteen_edges_ge_48 hG hGc
  have hEdges : G.edgeFinset.card = 48 := by omega
  obtain ⟨v, _, hCard, hExterior, widths, hWidths, eN, hN, hNear, hCross⟩ :=
    four_five_eighteen_edge48_normalized_root hG hGc hEdges
  obtain ⟨far, hFar, eS, hS, hFarRows⟩ := tight_twelve_exterior_labeling hG hGc v hCard hExterior
  have hMin := four_five_eighteen_sparse_degree_ge_five hG hGc hEdges.le
  exact no_physical_rooted_cut_of_unsat hG hGc v hN hS hNear hFarRows hCross
    (fun j => hMin (eS j)) (hUnsat far hFar widths hWidths)

open Classical in
theorem residual_eighteen_edges_ge_49_of_checked_cuts {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hChecks : ∀ far ∈ residualTwelveExactAtlasRows, ∀ widths ∈ eighteenCutWidths,
      ∃ trace, check trace (eighteenCutFormula far widths)) : 49 ≤ G.edgeFinset.card := by
  apply residual_eighteen_edges_ge_49_of_unsat_cuts hG hGc
  intro far hFar widths hWidths
  obtain ⟨trace, hTrace⟩ := hChecks far hFar widths hWidths
  exact check_sound trace _ hTrace

end Erdos151.Order67
