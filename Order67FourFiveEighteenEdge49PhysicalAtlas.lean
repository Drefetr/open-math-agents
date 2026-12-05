import Order67FourFiveEighteenEdge49Closure
import Order67FourFiveEighteenEdge49Far26Physical
import Order67FourFiveEighteenEdge49Far27Checked

/-! The two root branches reduce the order-eighteen density theorem to exact checked covers. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def EighteenEdge49Far27AtlasCovered : Prop :=
  ∀ (B : SimpleGraph (Fin 12)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
    B.edgeFinset.card = 27 → ∃ rows ∈ eighteenEdge49Far27Labels, Nonempty (B ≃g atlasGraphOfRows (n := 12) rows)

open Classical in
theorem eighteen_edge49_far27_excluded_of_atlas (hAtlas : EighteenEdge49Far27AtlasCovered)
    {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (hMin : ∀ x, 5 ≤ G.degree x) (v : Fin 18) (hv : G.degree v = 5)
    (hExterior : (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 27)
    (hNear : Nonempty ((atlasGraphOfRows (n := 5) eighteenEdge48CycleRows) ≃g
      G.induce (G.neighborFinset v : Set (Fin 18)))) : False := by
  have hSide : (Gᶜ.neighborFinset v).card = 12 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  obtain ⟨far, hFar, eS, hS, hOutside⟩ :=
    four_five_exterior_labeling_of_atlas hG hGc v hSide hExterior eighteenEdge49Far27Labels hAtlas
  exact eighteen_edge49_far27_excluded_of_replay_isos hG hGc hEdges hMin v hv hExterior hFar hNear
    ⟨residual_root_side_iso G _ eS hS (atlasGraphOfRows far) hOutside⟩

theorem residual_eighteen_edges_ge_50_of_checked_covers
    (hCuts : EighteenEdge49Far26CasesCovered) (hAtlas : EighteenEdge49Far27AtlasCovered)
    {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 50 ≤ G.edgeFinset.card :=
  four_five_eighteen_edges_ge_50_of_root_exclusions
    (fun _ _ => eighteen_edge49_far26_excluded_of_checked_cases hCuts)
    (fun _ _ => eighteen_edge49_far27_excluded_of_atlas hAtlas) hG hGc

end Erdos151.Order67
