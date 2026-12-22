import Order67TenAnchorCrossProfile
import Order67TenAnchorPhysicalCounts

/-! A size-two group must attain its baseline in either eleven-vertex profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_eleven_has_baseline_size_two {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨
      (privateGroup (G := G) I a).card = 3 ∨ (privateGroup (G := G) I a).card = 4)
    (hCounts : let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
      c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2))) :
    ∃ a ∈ I, (privateGroup (G := G) I a).card = 2 ∧
      crossContacts (G := G) I (residue (G := G) I) a = 3 := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let base := fun k : Nat => if k = 2 then 3 else if k = 3 then 8 else 14
  let extra := fun k : Nat => if k = 2 then 1 else 0
  change R.card = 11 at hR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card = 19 at hEdges
  change c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2)) at hCounts
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) + ordinary + (∑ a ∈ I, cross a) ≤ 13 * R.card at hBudget
  rw [residue_internal_degree_sum, hR, hEdges] at hBudget
  have hOrdinary := (ordinary_residue_contacts hLocal).2
  change 2 * R.card ≤ ordinary + ∑ a ∈ I, q a at hOrdinary
  rw [hR] at hOrdinary
  by_contra hNone
  have hCost (a : Fin 67) (ha : a ∈ I) : base (p a) + extra (p a) + q a ≤ cross a := by
    have hQ : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hOcc
    simp only [card_empty, zero_add] at hOcc
    have hCross := ten_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize a ha
    change tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) (q a) ≤ cross a at hCross
    have hpcode : (tenAnchorPrivateSize G I a).val = p a := ten_anchor_private_size_eq hNo14 hI hSize ha
    rw [hR] at hCross
    rcases hGroups a ha with hp | hp | hp
    · change p a = 2 at hp
      have hStrict : cross a ≠ 3 := fun h => hNone ⟨a, ha, hp, h⟩
      interval_cases hqa : q a <;>
        simp [tenAnchorConditionedCost, hpcode, hp] at hCross <;>
        simp [base, extra, hp] <;> omega
    · change p a = 3 at hp
      by_cases hZero : q a = 0 <;>
        simp [tenAnchorConditionedCost, hpcode, hp, hZero] at hCross <;>
        simp [base, extra, hp] <;> omega
    · change p a = 4 at hp
      have hZero : q a = 0 := by omega
      simp [tenAnchorConditionedCost, hpcode, hp] at hCross
      simp [base, extra, hp, hZero]
      omega
  have hBase : 82 ≤ ∑ a ∈ I, base (p a) := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize base]
    change 82 ≤ base 0 * c 0 + base 1 * c 1 + base 2 * c 2 + base 3 * c 3 + base 4 * c 4
    obtain ⟨h0, h1, hTwo | hTwo⟩ := hCounts <;> obtain ⟨h2, h3, h4⟩ := hTwo <;>
      simp [base, h0, h1, h2, h3, h4]
  have hExtra : 2 ≤ ∑ a ∈ I, extra (p a) := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize extra]
    change 2 ≤ extra 0 * c 0 + extra 1 * c 1 + extra 2 * c 2 + extra 3 * c 3 + extra 4 * c 4
    obtain ⟨_, _, hTwo | hTwo⟩ := hCounts <;> simp [extra, hTwo.1]
  have h := sum_le_sum hCost
  rw [sum_add_distrib, sum_add_distrib] at h
  omega

end Erdos151.Order67
