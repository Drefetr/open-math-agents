import Order67NineAnchorDensityTwentyNine
import Order67NineAnchorLinkCaps

/-! Bound the residual order in the effective-51 range. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_residue_order_le_twenty_eight {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    (residue (G := G) I).card ≤ 28 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  change R.card ≤ 28
  by_contra! hLarge
  have hBound := nine_anchor_residue_order_le_twenty_nine hG hNo14 hI hLocal hSize
  change R.card ≤ 29 at hBound
  have hOrder : R.card = 29 := by omega
  have hDensity := nine_anchor_actual_twenty_nine_density hG hNo14 hI hSize hOrder
  change 166 ≤ (G.induce (R : Set (Fin 67))).edgeFinset.card at hDensity
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hOrder] at hBudget
  have hOrd := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ord + (∑ a ∈ I, q a) at hOrd
  have hq (a : Fin 67) (ha : a ∈ I) : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
  have hQ : (∑ a ∈ I, q a) ≤ 18 := by
    have h := sum_le_sum hq
    rwa [sum_const, smul_eq_mul, hSize] at h
  have hCrossTotal : (∑ a ∈ I, c a) ≤ 5 := by omega
  have hCross (a : Fin 67) (ha : a ∈ I) : c a ≤ 5 :=
    (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) ha).trans hCrossTotal
  have hp (a : Fin 67) (ha : a ∈ I) : p a ≤ 1 := by
    obtain ⟨hSizeP, hCost⟩ := nine_anchor_actual_baseline_cross hG hNo14 hI hSize ha
    change p a ≤ 5 at hSizeP
    change nineAnchorBaselineCross R.card (p a) ≤ c a at hCost
    have hCap := hCross a ha
    rw [hOrder] at hCost
    interval_cases hP : p a <;> norm_num [nineAnchorBaselineCross, hP] at hCost ⊢ <;> omega
  have hCredit (a : Fin 67) (ha : a ∈ I) : 2 * p a + q a ≤ 2 := by
    by_cases hP : p a = 1
    · have hZero : q a = 0 := by
        by_contra! hPositive
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < q a by omega)
        have hCost := nine_anchor_one_private_unique_cross hG hNo14 hI hSize ha hP hx
        change R.card - 22 ≤ c a at hCost
        have hCap := hCross a ha
        omega
      omega
    · have hPBound := hp a ha
      have hQBound := hq a ha
      omega
  have hSum := sum_le_sum hCredit
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hCensus
  rw [hSize, hOrder] at hCensus
  omega

open Classical in
theorem nine_anchor_residue_order_ge_fifteen {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    15 ≤ (residue (G := G) I).card := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let s (a : Fin 67) := (tenAnchorLink (G := G) I a).card
  have hCredit (a : Fin 67) (ha : a ∈ I) : 5 * (s a + q a) + 17 * p a ≤ 85 := by
    obtain ⟨hOccupied, hQ, hCap⟩ := nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
    change p a + q a ≤ 5 at hOccupied
    change q a ≤ 2 at hQ
    change s a ≤ q a + nineAnchorRemainderCap (p a + q a) at hCap
    have hP : p a ≤ 5 := by omega
    interval_cases hP' : p a <;> interval_cases hQ' : q a <;>
      norm_num [nineAnchorRemainderCap, hP', hQ'] at hCap ⊢ <;> omega
  have hSum := sum_le_sum hCredit
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hSize] at hSum
  have hOrd := (ordinary_residue_contacts hLocal).2
  rw [ten_anchor_sum_ordinary_links I R] at hOrd
  change 2 * R.card ≤ (∑ a ∈ I, s a) + (∑ a ∈ I, q a) at hOrd
  have hCensus := local_anchor_packing_census (G := G) I
  change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + (∑ a ∈ I, p a) =
    2 * (67 - I.card - R.card) at hCensus
  rw [hSize] at hCensus
  change 15 ≤ R.card
  omega

end Erdos151.Order67
