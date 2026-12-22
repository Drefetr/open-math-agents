import Order67ThirteenHighTwelveNoEightAdjacentTenExclusiveBudget

/-! An extra exclusive low tightens the adjacent P budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (exclusiveLows)

open Classical in
theorem rank_twelve_no_eight_adjacent_tens_extra_a_exclusive_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r v u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : Bare G p r)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (huA : u ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (huQ : u ∉ aHighsMeetingGradeTen G H) (hu4 : 4 ≤ (exclusiveLows G H u).card) :
    3 * (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card +
      2 * (aHighsMeetingGradeTen G H).card + 1 ≤ 44 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Q := aHighsMeetingGradeTen G H
  let E := A.biUnion (exclusiveLows G H)
  let P := (lows H).filter (Bare G p)
  let R := (lows H).filter (Bare G r)
  have hPair : (A : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    exact hne ((mem_filter.mp hlx).2.2 y (mem_filter.mp hy).1 (mem_filter.mp hly).2.1).symm
  have hEach : ∀ x ∈ A, 3 + (if x ∈ Q then 2 else 0) + (if x = u then 1 else 0) ≤ (exclusiveLows G H x).card := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hxType := (mem_filter.mp hx).2
    have hBounds := rank_twelve_no_eight_a_exclusive_low_bounds c hH hAlpha hSpokes hxH hxType.1 hxType.2
    by_cases hxu : x = u
    . subst x
      have huQ' : u ∉ Q := huQ
      simp [huQ']
      omega
    . by_cases hxQ : x ∈ Q
      . obtain ⟨hxA, t, htH, ht10, hxt⟩ := mem_filter.mp hxQ
        have hc := hBounds.2 t htH ht10 hxt
        simp [hxQ, hxu]
        omega
      . simp [hxQ, hxu]
        omega
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at hSum
  have hInd : (∑ x ∈ A, if x ∈ Q then 2 else 0) = 2 * Q.card := by
    have he : A.filter (fun x => x ∈ Q) = Q := by
      have hQsub : Q ⊆ A := filter_subset _ _
      ext x
      simp only [mem_filter]
      constructor
      . exact fun h => h.2
      . exact fun h => ⟨hQsub h, h⟩
    rw [← sum_filter, he, sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hInd] at hSum
  have hSingle : (∑ x ∈ A, if x = u then 1 else 0) = 1 := by
    rw [sum_eq_single u]
    . simp
    . intro x hx hxu; simp [hxu]
    . intro hn; exact False.elim (hn huA)
  rw [hSingle] at hSum
  have hLower : 3 * A.card + 2 * Q.card + 1 ≤ E.card := by
    change 3 * A.card + 2 * Q.card + 1 ≤ (A.biUnion (exclusiveLows G H)).card
    rw [card_biUnion hPair]
    omega
  have hp5 : P.card = 5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hDisj : Disjoint E P := by
    apply Finset.disjoint_left.mpr
    intro l hlE hlP
    obtain ⟨a, haA, hla⟩ := mem_biUnion.mp hlE
    have hpl := (mem_filter.mp hlP).2
    have hpa := (mem_filter.mp hla).2.2 p hpH hpl
    have ha9 := (mem_filter.mp haA).2.1
    rw [← hpa] at ha9
    omega
  have hr5 : R.card = 5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hv9 hv7).2
  have hDisjER : Disjoint E R := by
    apply Finset.disjoint_left.mpr
    intro l hlE hlR
    obtain ⟨a, haA, hla⟩ := mem_biUnion.mp hlE
    have hrl := (mem_filter.mp hlR).2
    have hra := (mem_filter.mp hla).2.2 r hrH hrl
    have ha9 := (mem_filter.mp haA).2.1
    rw [← hra] at ha9
    omega
  have hDisjPR : Disjoint P R := by
    apply Finset.disjoint_left.mpr
    intro l hlP hlR
    have hpl := (mem_filter.mp hlP).2
    have hrl := (mem_filter.mp hlR).2
    exact hpr.2 ⟨l, hpl.1.symm, hrl.1.symm⟩
  have hSub : E ∪ P ∪ R ⊆ lows H := by
    intro l hl
    rcases mem_union.mp hl with hl | hl
    . rcases mem_union.mp hl with hl | hl
      . obtain ⟨a, ha, hla⟩ := mem_biUnion.mp hl
        exact (mem_filter.mp hla).1
      . exact (mem_filter.mp hl).1
    . exact (mem_filter.mp hl).1
  have hCap := card_le_card hSub
  have hDisjUnion : Disjoint (E ∪ P) R := disjoint_union_left.mpr ⟨hDisjER, hDisjPR⟩
  rw [card_union_of_disjoint hDisjUnion, card_union_of_disjoint hDisj, hp5, hr5] at hCap
  have hLows : (lows H).card = 54 := by simp [lows, card_sdiff, hH]
  change 3 * A.card + 2 * Q.card + 1 ≤ 44
  omega

#print axioms rank_twelve_no_eight_adjacent_tens_extra_a_exclusive_budget
end Erdos151.Order67
