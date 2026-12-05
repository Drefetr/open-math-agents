import Order67FourFiveEighteenEdge49DegreeFour
import Order67FourFiveEighteenEdge49Root
import Order67NineAnchorEighteenFiftyOneBoundary

/-! Compose the two selected-root exclusions with the checked order-eighteen density floor. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem four_five_eighteen_edges_ge_50_of_root_exclusions
    (hFar26 : ∀ (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj],
      G.CliqueFree 4 → Gᶜ.CliqueFree 5 → G.edgeFinset.card = 49 → (∀ x, 5 ≤ G.degree x) →
      ∀ v, G.degree v = 5 → 27 ≤ (∑ y ∈ G.neighborFinset v, G.degree y) →
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 26 → False)
    (hFar27 : ∀ (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj],
      G.CliqueFree 4 → Gᶜ.CliqueFree 5 → G.edgeFinset.card = 49 → (∀ x, 5 ≤ G.degree x) →
      ∀ v, G.degree v = 5 →
      (G.induce (Gᶜ.neighborFinset v : Set (Fin 18))).edgeFinset.card = 27 →
      Nonempty ((atlasGraphOfRows (n := 5) eighteenEdge48CycleRows) ≃g
        G.induce (G.neighborFinset v : Set (Fin 18))) → False)
    {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 50 ≤ G.edgeFinset.card := by
  have hLower := residual_eighteen_edges_ge_49 hG hGc
  by_contra! hUpper
  have hEdges : G.edgeFinset.card = 49 := by omega
  have hMin := eighteen_edge49_min_degree_ge_five hG hGc hEdges
  obtain ⟨v, hv, hSum, hCut⟩ := eighteen_edge49_tight_root hG hGc hEdges hMin
  dsimp only at hCut
  rcases hCut with hCut | ⟨hCut, hIso⟩
  · exact hFar26 G hG hGc hEdges hMin v hv hSum hCut
  · exact hFar27 G hG hGc hEdges hMin v hv hCut hIso

open Classical in
theorem nine_anchor_eighteen_effective_ge_52_of_density
    (hDensity : ∀ (B : SimpleGraph (Fin 18)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → 50 ≤ B.edgeFinset.card)
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 18) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hEff
  have hActual := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder hDensity
  have hExact := nine_anchor_eighteen_effective_fifty_one_edges_eq_49 hG hNo14 hI hLocal hSize hOrder
    (by omega : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51)
  omega

end Erdos151.Order67
