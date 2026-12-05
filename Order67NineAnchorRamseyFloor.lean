import Order67FourFiveEighteenExactMinimum
import Order67NineAnchorDensityTwentyNine
import Order67NineAnchorSeventeenFiftyTwo

/-! The order-eighteen Ramsey minimum excludes the final nine-anchor residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_eighteen_edges_ge_fifty
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 18) :
    50 ≤ (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card :=
  nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => four_five_eighteen_edges_ge_50)

open Classical in
theorem effective_floor_at_local_nine_from_ramsey_minimum
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hSize : I.card = 9) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hLess
  obtain ⟨hOrder, hEdges⟩ := nine_anchor_effective_fifty_one_forces_eighteen
    hG hNo14 hI hLocal hSize (by omega)
  have hLower := nine_anchor_eighteen_edges_ge_fifty hG hNo14 hI hSize hOrder
  omega

end Erdos151.Order67
