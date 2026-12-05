import Order67FourFiveEighteenEdge49Far26
import Order67FourFiveRootWidthOrbit

/-! Exact crossing-width representatives for the 26-edge exterior branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph ResidualRootOrbit

def eighteenEdge49Far26Representatives (index : Nat) : List (List Nat) :=
  match index with
  | 5 => [[4, 2, 2, 3, 3], [5, 2, 2, 2, 3], [6, 2, 2, 2, 2]]
  | 8 => [[3, 3, 2, 2, 4], [3, 3, 2, 3, 3], [3, 4, 2, 2, 3], [3, 4, 2, 3, 2],
      [3, 4, 3, 2, 2], [3, 5, 2, 2, 2], [4, 4, 2, 2, 2]]
  | 9 => [[2, 2, 2, 2, 5], [2, 2, 2, 3, 4], [2, 2, 3, 3, 3], [2, 2, 3, 4, 2], [2, 3, 3, 2, 3]]
  | 10 => [[3, 3, 3, 3, 2], [3, 3, 3, 4, 1], [3, 3, 4, 2, 2], [3, 3, 4, 3, 1],
      [3, 3, 5, 2, 1], [3, 4, 4, 2, 1], [4, 3, 3, 3, 1], [4, 3, 4, 2, 1]]
  | 11 => [[3, 2, 2, 4, 2], [3, 2, 3, 3, 2], [3, 3, 2, 4, 1], [3, 3, 3, 3, 1],
      [4, 2, 2, 3, 2], [4, 3, 2, 3, 1], [5, 2, 2, 2, 2], [5, 3, 2, 2, 1]]
  | 12 => [[3, 3, 3, 3, 2], [3, 3, 3, 4, 1], [3, 3, 3, 5, 0], [3, 3, 4, 4, 0]]
  | _ => []

private def far26LinkPermutations : Nat → List (Array Nat)
  | 5 => [#[0, 1, 2, 3, 4], #[0, 1, 3, 2, 4], #[0, 2, 1, 4, 3],
      #[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2], #[0, 3, 4, 1, 2],
      #[0, 4, 2, 3, 1], #[0, 4, 3, 2, 1]]
  | 8 => [#[0, 1, 2, 3, 4], #[1, 0, 3, 2, 4]]
  | 9 => [#[0, 1, 2, 3, 4], #[0, 2, 1, 4, 3], #[1, 0, 3, 2, 4],
      #[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3], #[2, 4, 0, 3, 1],
      #[3, 1, 4, 0, 2], #[3, 4, 1, 2, 0], #[4, 2, 3, 0, 1],
      #[4, 3, 2, 1, 0]]
  | 10 => [#[0, 1, 2, 3, 4], #[0, 2, 1, 3, 4]]
  | 11 => [#[0, 1, 2, 3, 4], #[0, 1, 3, 2, 4]]
  | 12 => [#[0, 1, 2, 3, 4], #[0, 1, 3, 2, 4], #[0, 2, 1, 3, 4],
      #[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4], #[0, 3, 2, 1, 4],
      #[1, 0, 2, 3, 4], #[1, 0, 3, 2, 4], #[1, 2, 0, 3, 4],
      #[1, 2, 3, 0, 4], #[1, 3, 0, 2, 4], #[1, 3, 2, 0, 4],
      #[2, 0, 1, 3, 4], #[2, 0, 3, 1, 4], #[2, 1, 0, 3, 4],
      #[2, 1, 3, 0, 4], #[2, 3, 0, 1, 4], #[2, 3, 1, 0, 4],
      #[3, 0, 1, 2, 4], #[3, 0, 2, 1, 4], #[3, 1, 0, 2, 4],
      #[3, 1, 2, 0, 4], #[3, 2, 0, 1, 4], #[3, 2, 1, 0, 4]]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem far26_orbits_checked : ∀ index : Fin 14,
    let near := atlasLevel5Rows[index.val]?.getD #[]
    (4 ≤ (atlasGraphOfRows (n := 5) near).edgeFinset.card ∧ (atlasGraphOfRows (n := 5) near).edgeFinset.card ≤ 5) →
    fourFiveWidthOrbitCheck 5 near (far26LinkPermutations index.val) (eighteenEdge49Far26Widths near)
      (eighteenEdge49Far26Representatives index.val) = true := by
  decide +kernel

open Classical in
theorem eighteen_edge49_far26_normalized_root {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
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
      ∃ widths ∈ eighteenEdge49Far26Representatives index.val,
        ∀ i : Fin 5, (residualRootLabeledSelection G eS eN i.val).card = widths[i.val]?.getD 0 := by
  obtain ⟨index, far, eN, eS, hFar, hN, hS, hNear, hOutside, hLink, hWidths⟩ :=
    eighteen_edge49_far26_labeled_root hG hGc hEdges hMin v hv hExcess hFar26
  obtain ⟨widths, hWidth, f, hF, hAdj, hCross⟩ :=
    four_five_root_width_orbit_of_check v _ eN eS hN hNear hWidths (far26_orbits_checked index hLink)
  exact ⟨index, far, f, eS, hFar, hF, hS, hAdj, hOutside, widths, hWidth, hCross⟩

end Erdos151.Order67
