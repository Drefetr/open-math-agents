import Order67FourFiveEighteenEdge49Far27
import Order67FourFiveEighteenEdge49Far27Replay

/-! Exclusion of the five-cycle branch for every replayed 27-edge exterior label. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- An exterior labeled by any of the 177 replayed arrays cannot extend to the
specified 49-edge graph. Exterior atlas coverage is a separate hypothesis. -/
theorem eighteen_edge49_far27_excluded_of_replay_label
    {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) (v : Fin 18) (hv : G.degree v = 5)
    (hExterior : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 27)
    {far : Array Nat} (hLabel : far ∈ eighteenEdge49Far27Labels)
    {eS : Fin 12 ↪ Fin 18} {eN : Fin 5 ↪ Fin 18}
    (hS : univ.map eS = Gᶜ.neighborFinset v) (hN : univ.map eN = G.neighborFinset v)
    (hNear : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows eighteenEdge48CycleRows).Adj i j)
    (hFar : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j) : False := by
  obtain ⟨data, he, hCheck⟩ := eighteen_edge49_far27_label_has_check hLabel
  rw [← he] at hFar
  exact eighteen_edge49_far27_excluded_of_checked_label hG hGc hEdges hMin v hv hExterior hS hN hNear hFar hCheck

open Classical in
private theorem far27_label_embedding_of_iso {n d : Nat} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {rows : Array Nat} (iso : (atlasGraphOfRows (n := d) rows) ≃g G.induce (S : Set (Fin n))) :
    ∃ e : Fin d ↪ Fin n, univ.map e = S ∧
      ∀ i j, G.Adj (e i) (e j) ↔ (atlasGraphOfRows rows).Adj i j := by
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

open Classical in
/-- Apply the labeled crossing exclusion directly to the near and exterior isomorphisms. -/
theorem eighteen_edge49_far27_excluded_of_replay_isos
    {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) (v : Fin 18) (hv : G.degree v = 5)
    (hExterior : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 27)
    {far : Array Nat} (hLabel : far ∈ eighteenEdge49Far27Labels)
    (hNear : Nonempty ((atlasGraphOfRows (n := 5) eighteenEdge48CycleRows) ≃g
        G.induce (G.neighborFinset v : Set (Fin 18))))
    (hFar : Nonempty ((atlasGraphOfRows (n := 12) far) ≃g
        G.induce (Gᶜ.neighborFinset v : Set (Fin 18)))) : False := by
  obtain ⟨eN, heN, hNAdj⟩ := far27_label_embedding_of_iso (Classical.choice hNear)
  obtain ⟨eS, heS, hSAdj⟩ := far27_label_embedding_of_iso (Classical.choice hFar)
  exact eighteen_edge49_far27_excluded_of_replay_label hG hGc hEdges hMin v hv hExterior hLabel
    heS heN hNAdj hSAdj

end Erdos151.Order67
