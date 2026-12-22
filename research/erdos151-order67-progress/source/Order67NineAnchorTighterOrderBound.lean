import Order67NineAnchorLargeDensity
import Order67NineAnchorOrderBound
import Order67NineAnchorCrossCosts
import Order67ResidualRootDensityStronger

/-! The effective-51 degree budget excludes residues of order 27 and 28. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_residue_order_le_twenty_six {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    (residue (G := G) I).card ≤ 26 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  have hUpper := nine_anchor_residue_order_le_twenty_eight hG hNo14 hI hLocal hSize hPack
  change R.card ≤ 28 at hUpper
  change R.card ≤ 26
  by_contra! hLarge
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum] at hBudget
  change 2 * edges + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  have hOrd := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ord + (∑ a ∈ I, q a) at hOrd
  by_cases hOrder : R.card = 27
  · have hDensity : 141 ≤ edges := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
      (fun _ _ hGc hInd => residual_twenty_seven_edges_ge_141_of_fifteen_density hGc hInd
        (fun _ _ => residual_fifteen_edges_ge_48))
    have hCensus := local_anchor_packing_census (G := G) I
    change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
      2 * (67 - I.card - R.card) at hCensus
    rw [hSize, hOrder] at hCensus
    have hPoint (a : Fin 67) (ha : a ∈ I) : 8 * p a + q a ≤ 8 + c a := by
      obtain ⟨hOcc, hQ, _⟩ := nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
      change p a + q a ≤ 5 at hOcc
      change q a ≤ 2 at hQ
      have hP : p a ≤ 5 := by omega
      have hCost := nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha
      change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at hCost
      rw [hOrder] at hCost
      interval_cases hp' : p a <;> interval_cases hq' : q a <;>
        norm_num [nineAnchorConditionedCross, nineAnchorBaselineCross, nineAnchorUniqueCross] at hCost ⊢ <;>
        omega
    have hCross := sum_le_sum hPoint
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hSize] at hCross
    omega
  · have hOrder' : R.card = 28 := by omega
    have hDensity : 168 ≤ edges := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder'
      (fun _ _ hGc hInd => residual_twenty_eight_edges_ge_168_of_fifteen_density hGc hInd
        (fun _ _ => residual_fifteen_edges_ge_48))
    have hQ : (∑ a ∈ I, q a) ≤ 18 := by
      have h := sum_le_sum (s := I) (fun _ ha => ten_anchor_unique_le_two hG hLocal ha)
      rwa [sum_const, smul_eq_mul, hSize] at h
    omega

end Erdos151.Order67
