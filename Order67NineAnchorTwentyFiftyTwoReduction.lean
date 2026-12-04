import Order67NineAnchorTwentySeventyOneBudget
import Order67NineAnchorTwentySeventyOneCut
import Order67NineAnchorDisjointTriangle
import Order67NineAnchorTwentyTriangleLinks

/-! At effective sum at most 51, an order-20 residue has at most 70 edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_twenty_effective_fifty_one_edge_cap {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 20)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 70 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  change R.card = 20 at hOrder
  change edges ≤ 70
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hCensus
  rw [hSize, hOrder] at hCensus
  have hPack : 25 ≤ ∑ a ∈ I, p a := by omega
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hOrder] at hBudget
  have hOrd := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ord + (∑ a ∈ I, q a) at hOrd
  rw [hOrder] at hOrd
  have hLink (a : Fin 67) (ha : a ∈ I) : p a + q a ≤ 5 ∧ q a ≤ 2 := by
    have h := nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
    exact ⟨h.1, h.2.1⟩
  have hCross (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 20 (p a) (q a) ≤ c a := by
    have h := nine_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  obtain ⟨hCap, hProfile⟩ :=
    nine_anchor_twenty_fifty_one_sparse_profile (e := edges) p q c hSize hPack hOrd hBudget hLink hCross
  by_contra! hHigh
  obtain ⟨⟨a, ha, haP, haC⟩, hZeroProfile⟩ := hProfile (by omega)
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  let U := R \ T
  obtain ⟨hT, hInd, hU, hNoCross⟩ :=
    nine_anchor_twenty_seventy_one_cut hG hNo14 hI hSize ha hOrder hCap haP haC.le
  have hTR : T ⊆ R := fun _ ht => (mem_tenAnchorUntouched.mp ht).1
  have hR : T ∪ U = residue (G := G) I := union_sdiff_of_subset hTR
  have hDis : Disjoint T U := Finset.disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp hu).2 ht
  have hQ := nine_anchor_disjoint_triangle_unique_sum_zero hG hNo14 hI hSize hR hDis hT hInd hU hNoCross
  obtain ⟨hSizes, hFour⟩ := hZeroProfile hQ
  exact nine_anchor_twenty_triangle_profile_absurd hG hNo14 hI hLocal hSize hR hDis hOrder hU
    hNoCross hQ hSizes hFour

end Erdos151.Order67
