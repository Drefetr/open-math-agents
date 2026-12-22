import Order67FourFiveEighteenEdge49Far26
import Order67FourFiveEighteenEdge49Far27Checked
import Order67ResidualTwelveExactAtlasTwentySeven

/-! Exclude the 27-edge exterior at a degree-five root with a five-cycle link. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- The 27-edge exterior branch has no graph with the specified order and clique bounds. -/
theorem eighteen_edge49_far27_excluded
    {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) (v : Fin 18) (hv : G.degree v = 5)
    (hExterior : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 27)
    (hNear : Nonempty ((atlasGraphOfRows (n := 5) eighteenEdge48CycleRows) ≃g
      G.induce (G.neighborFinset v : Set (Fin 18)))) : False := by
  have hSide : (Gᶜ.neighborFinset v).card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  obtain ⟨far, hFar, eS, hS, hOutside⟩ :=
    four_five_exterior_labeling_of_atlas hG hGc v hSide hExterior eighteenEdge49Far27Labels (by
      intro B _ hB hBc hE
      obtain ⟨target, ht, hi⟩ := residual_twelve_twenty_seven_atlas hB hBc hE
      obtain ⟨rows, hr, rfl⟩ := List.mem_map.mp ht
      exact ⟨rows, hr, hi⟩)
  exact eighteen_edge49_far27_excluded_of_replay_isos hG hGc hEdges hMin v hv hExterior hFar hNear
    ⟨residual_root_side_iso G _ eS hS (atlasGraphOfRows far) hOutside⟩

#print axioms eighteen_edge49_far27_excluded

end Erdos151.Order67
