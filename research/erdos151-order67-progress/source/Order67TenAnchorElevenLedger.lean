import Order67TenAnchorElevenBudget
import Order67TenAnchorElevenCosts

/-! The tight eleven-vertex budget leaves at most one ordinarily unique vertex. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_eleven_tight_ledger {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 11)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 19)
    (hGroups : ∀ a ∈ I, (privateGroup (G := G) I a).card = 2 ∨
      (privateGroup (G := G) I a).card = 3 ∨ (privateGroup (G := G) I a).card = 4)
    (hCounts : let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
      c 0 = 0 ∧ c 1 = 0 ∧ ((c 2 = 3 ∧ c 3 = 4 ∧ c 4 = 3) ∨ (c 2 = 2 ∧ c 3 = 6 ∧ c 4 = 2)))
    (hNoBare : ∀ x ∈ residue (G := G) I, ∀ y ∈ residue (G := G) I, ¬ Bare G x y) :
    let R := residue (G := G) I
    let q := fun a => (ordinaryUnique (G := G) I R a).card
    (∀ a ∈ I, (privateGroup (G := G) I a).card = 2 → q a = 0 ∧ crossContacts (G := G) I R a ≤ 4) ∧
      (∑ a ∈ I, q a) ≤ 1 ∧
      (tenAnchorGroupCount I (tenAnchorPrivateSize G I) 2 = 3 → (∑ a ∈ I, q a) = 0) := by
  classical
  let R := residue (G := G) I
  let p := fun a => (privateGroup (G := G) I a).card
  let q := fun a => (ordinaryUnique (G := G) I R a).card
  let cross := crossContacts (G := G) I R
  let ordinary := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let c := tenAnchorGroupCount I (tenAnchorPrivateSize G I)
  let base := fun k : Nat => if k = 2 then 3 else if k = 3 then 8 else 14
  let extra := fun a => cross a - (base (p a) + q a)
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
  have hBase : (∑ a ∈ I, base (p a)) = 80 + c 2 := by
    rw [ten_anchor_sum_private_size_weights hNo14 hI hSize base]
    change base 0 * c 0 + base 1 * c 1 + base 2 * c 2 + base 3 * c 3 + base 4 * c 4 = 80 + c 2
    obtain ⟨h0, h1, hTwo | hTwo⟩ := hCounts <;> obtain ⟨h2, h3, h4⟩ := hTwo <;>
      simp [base, h0, h1, h2, h3, h4]
  have hTwoMin : 2 ≤ c 2 := hCounts.2.2.elim (fun h => by omega) (fun h => by omega)
  have hQFour (a : Fin 67) (ha : a ∈ I) (hp : p a = 4) : q a = 0 := by
    have h := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at h
    simp only [card_empty, zero_add, hp] at h
    omega
  have hRow (a : Fin 67) (ha : a ∈ I) :
      base (p a) + q a + extra a = cross a ∧ (p a = 2 → 0 < q a → 2 ≤ extra a) ∧
      (p a = 3 → q a ≤ extra a) := by
    have hQ : q a ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize ha (empty_subset _)
      (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + p a + q a ≤ 4 at hOcc
    simp only [card_empty, zero_add] at hOcc
    have hCross := ten_anchor_actual_conditioned_cross hG hNo14 hI hLocal hSize a ha
    change tenAnchorConditionedCost R.card (tenAnchorPrivateSize G I a) (q a) ≤ cross a at hCross
    have hpcode : (tenAnchorPrivateSize G I a).val = p a := ten_anchor_private_size_eq hNo14 hI hSize ha
    rw [hR] at hCross
    by_cases hZero : q a = 0
    · rcases hGroups a ha with hp | hp | hp <;> change p a = _ at hp <;>
        simp [tenAnchorConditionedCost, hpcode, hp, hZero] at hCross <;>
        simp [base, extra, hp, hZero] <;> omega
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < q a from Nat.pos_of_ne_zero hZero)
      have hCheap := ten_anchor_eleven_unique_cross_cost hG hNo14 hI hSize ha hR hNoBare hx
      change (p a = 2 → 7 ≤ cross a) ∧ (p a = 3 → 10 ≤ cross a) at hCheap
      rcases hGroups a ha with hp | hp | hp <;> change p a = _ at hp
      · have h := hCheap.1 hp
        simp [base, extra, hp]
        omega
      · have h := hCheap.2 hp
        simp [base, extra, hp]
        omega
      · exact (hZero (hQFour a ha hp)).elim
  have hLedger : (∑ a ∈ I, cross a) = (80 + c 2) + (∑ a ∈ I, q a) + ∑ a ∈ I, extra a := by
    rw [← hBase, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a ha => (hRow a ha).1.symm
  have hExtra : c 2 + (∑ a ∈ I, extra a) ≤ 3 := by omega
  have hExtraOne (a : Fin 67) (ha : a ∈ I) : extra a ≤ 1 := by
    have h := single_le_sum (fun a _ => Nat.zero_le (extra a)) ha
    omega
  have hTwoZero (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : q a = 0 := by
    by_contra! hn
    have h := (hRow a ha).2.1 hp (Nat.pos_of_ne_zero hn)
    have hl := hExtraOne a ha
    omega
  have hQSum : (∑ a ∈ I, q a) ≤ ∑ a ∈ I, extra a := by
    apply sum_le_sum
    intro a ha
    rcases hGroups a ha with hp | hp | hp
    · rw [hTwoZero a ha hp]
      exact Nat.zero_le _
    · exact (hRow a ha).2.2 hp
    · rw [hQFour a ha hp]
      exact Nat.zero_le _
  change (∀ a ∈ I, p a = 2 → q a = 0 ∧ cross a ≤ 4) ∧
    (∑ a ∈ I, q a) ≤ 1 ∧ (c 2 = 3 → (∑ a ∈ I, q a) = 0)
  refine ⟨?_, by omega, fun _ => by omega⟩
  intro a ha hp
  change p a = 2 at hp
  have hq := hTwoZero a ha hp
  have hex := hExtraOne a ha
  have h := (hRow a ha).1
  simp [base, hp, hq] at h
  exact ⟨hq, by omega⟩

end Erdos151.Order67
