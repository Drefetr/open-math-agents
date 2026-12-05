import Order67FourFiveEighteenRupVerifiedDensity
import Order67FourFiveNineteenEdge56
import Order67NineAnchorNineteenFiftyTwoReduction
import Order67NineAnchorTwentyTighterEdgeCap

/-! Consequences of the checked order-eighteen density floor for nine-anchor residues. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem residual_nineteen_edges_ge_57 {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 57 ≤ G.edgeFinset.card :=
  residual_nineteen_edges_ge_57_of_eighteen_floor hG hGc (fun _ _ => residual_eighteen_edges_ge_49)

theorem residual_twenty_edges_ge_64 {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 64 ≤ G.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset (Fin 20))) (fun v _ =>
    four_five_degree_budget_of_deletion hG hGc (fun _ _ => residual_nineteen_edges_ge_57) v)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin,
    G.sum_degrees_eq_twice_card_edges] at h
  omega

open Classical in
theorem nine_anchor_nineteen_effective_ge_52 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 19) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hUpper := nine_anchor_nineteen_effective_fifty_one_edges_eq_56 hG hNo14 hI hLocal hSize hOrder (by omega)
  have hLower := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_nineteen_edges_ge_57)
  omega

open Classical in
theorem nine_anchor_twenty_effective_fifty_one_edges_eq_64 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 20)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 64 := by
  have hUpper := nine_anchor_twenty_effective_fifty_one_edge_cap_64 hG hNo14 hI hLocal hSize hOrder hEff
  have hLower := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_twenty_edges_ge_64)
  omega

end Erdos151.Order67
