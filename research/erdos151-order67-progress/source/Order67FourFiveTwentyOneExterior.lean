import Order67ResidualFourteenAtlasWitness
import Order67FourFiveTwentyOneTight

/-! A tight order-21 root has a labeled exact order-14 exterior. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem twenty_one_tight_fourteen_exterior_labeling
    {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin 21)
    (hCard : (Gᶜ.neighborFinset v).card = 14)
    (hEdges : (G.induce (Gᶜ.neighborFinset v : Set (Fin 21))).edgeFinset.card = 41)
    (graphs : List (Array Nat))
    (hAtlas : ∀ (B : SimpleGraph (Fin 14)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → B.edgeFinset.card = 41 →
      ∃ C ∈ residualFourteenCatalogue graphs, Nonempty (B ≃g C)) :
    ∃ rows ∈ graphs, ∃ eS : Fin 14 ↪ Fin 21,
      univ.map eS = Gᶜ.neighborFinset v ∧
      ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows rows).Adj i j := by
  let S := Gᶜ.neighborFinset v
  let e : Fin 14 ≃ S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hCard)).symm
  let f : Fin 14 ↪ Fin 21 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := (G.induce (S : Set (Fin 21))).comap e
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
  have hIso : B ≃g G.induce (S : Set (Fin 21)) := Iso.comap e _
  obtain ⟨target, hTarget, ⟨relabel⟩⟩ := hAtlas B hB hBc (hIso.card_edgeFinset_eq.trans hEdges)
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

end Erdos151.Order67
