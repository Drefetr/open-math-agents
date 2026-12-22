import Order67ThirteenHighTwelveNoEightTenANonadjacentTensThirdMeetsA

/-! At ten A, two nonadjacent grade-ten highs are impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_ten_a_nonadjacent_tens_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r) (hNoPR : ¬ Bare G p r)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Q := aHighsMeetingGradeTen G H
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrNotA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨hpH, hpNotA⟩
  have hrOut : r ∈ H \ A := mem_sdiff.mpr ⟨hrH, hrNotA⟩
  have hAsub : A ⊆ H := filter_subset _ _
  have hA10' : A.card = 10 := hA10
  have hOut3 : (H \ A).card = 3 := by rw [card_sdiff_of_subset hAsub, hH, hA10']
  have hrErase : r ∈ (H \ A).erase p := mem_erase.mpr ⟨Ne.symm hpr, hrOut⟩
  have hNon : (((H \ A).erase p).erase r).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hrErase, card_erase_of_mem hpOut, hOut3]; omega)
  obtain ⟨q, hq⟩ := hNon
  have hqr : q ≠ r := (mem_erase.mp hq).1
  have hqp : q ≠ p := (mem_erase.mp (mem_erase.mp hq).2).1
  have hqOut := (mem_erase.mp (mem_erase.mp hq).2).2
  have hqH := (mem_sdiff.mp hqOut).1
  have hqNotA := (mem_sdiff.mp hqOut).2
  have hCount := rank_twelve_no_eight_ten_a_nonadjacent_tens_neighbor_count c hH hAlpha hSpokes
    hA10 hpH hp10 hrH hr10 hpr hNoPR hqOut hqp hqr hvH hv9 hv7
  have hBudget := rank_twelve_no_eight_a_grade_ten_exclusive_budget c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7
  change 3 * A.card + 2 * Q.card ≤ 49 at hBudget
  by_cases hpq : Bare G p q
  . obtain ⟨u, huA, huq⟩ := rank_twelve_no_eight_ten_a_nonadjacent_tens_third_meets_a c hH hAlpha hSpokes
      hA10 hpH hp10 hrH hr10 hpr hqOut hqp hqr hpq hvH hv9 hv7
    have huH := (mem_filter.mp huA).1
    have huType := (mem_filter.mp huA).2
    have hq5 := rank_twelve_no_eight_nine_seven_high_neighbor_spokes_ge_five c hH hAlpha hSpokes
      huH huType.1 huType.2 hqH huq
    have hLow := rank_twelve_no_eight_a_grade_ten_neighbor_low_budget c hH hAlpha hSpokes
      hpH hp10 hqH hqNotA hpq hvH hv9 hv7
    change 3 * A.card + 2 * Q.card + spokes G H q ≤ 49 at hLow
    have hQ8 : 8 ≤ Q.card := by
      change 8 + (if Bare G p q then 0 else 1) + (if Bare G r q then 0 else 1) ≤ Q.card at hCount
      by_cases hrq : Bare G r q <;> simp [hpq, hrq] at hCount <;> omega
    omega
  . by_cases hrq : Bare G r q
    . have hNoRP : ¬ Bare G r p := fun he => hNoPR ⟨he.1.symm, fun ⟨z, hpz, hrz⟩ => he.2 ⟨z, hrz, hpz⟩⟩
      obtain ⟨u, huA, huq⟩ := rank_twelve_no_eight_ten_a_nonadjacent_tens_third_meets_a c hH hAlpha hSpokes
        hA10 hrH hr10 hpH hp10 (Ne.symm hpr) hqOut hqr hqp hrq hvH hv9 hv7
      have huH := (mem_filter.mp huA).1
      have huType := (mem_filter.mp huA).2
      have hq5 := rank_twelve_no_eight_nine_seven_high_neighbor_spokes_ge_five c hH hAlpha hSpokes
        huH huType.1 huType.2 hqH huq
      have hLow := rank_twelve_no_eight_a_grade_ten_neighbor_low_budget c hH hAlpha hSpokes
        hrH hr10 hqH hqNotA hrq hvH hv9 hv7
      change 3 * A.card + 2 * Q.card + spokes G H q ≤ 49 at hLow
      have hQ8 : 8 ≤ Q.card := by
        change 8 + (if Bare G p q then 0 else 1) + (if Bare G r q then 0 else 1) ≤ Q.card at hCount
        simp [hpq, hrq] at hCount
        omega
      omega
    . change 8 + (if Bare G p q then 0 else 1) + (if Bare G r q then 0 else 1) ≤ Q.card at hCount
      simp [hpq, hrq] at hCount
      omega

#print axioms rank_twelve_no_eight_ten_a_nonadjacent_tens_impossible
end Erdos151.Order67
