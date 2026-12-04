import Order67FourFiveDensitySeventeen
import Order67NineAnchorDensityTwentyNine
import Order67NineAnchorFiftyArithmetic

/-! A seventeen-vertex residue forces effective sum at least 51. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_seventeen_effective_ge_51 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 17) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let s (a : Fin 67) := (tenAnchorLink (G := G) I a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change R.card = 17 at hOrder
  have hFloor : 41 ≤ edges := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_seventeen_edges_ge_41)
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hCensus
  rw [hSize, hOrder] at hCensus
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hOrder] at hBudget
  change 2 * edges + ord + (∑ a ∈ I, c a) ≤ 221 at hBudget
  have hOrd0 := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ord + (∑ a ∈ I, q a) at hOrd0
  have hLinks : 34 ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a) := by
    unfold ord at hOrd0
    rwa [hOrder, ten_anchor_sum_ordinary_links I R] at hOrd0
  have hOrd : 34 ≤ ord + (∑ a ∈ I, q a) := by rwa [hOrder] at hOrd0
  have hCross (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 17 (p a) (q a) ≤ c a := by
    have h := nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  have h := nine_anchor_seventeen_private_score p q s c hSize hOrd hLinks hBudget
    (fun _ ha => nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha) hCross
  omega

end Erdos151.Order67
