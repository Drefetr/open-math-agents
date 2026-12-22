import Order67ThirteenHighTwelveNoEightTenAInactiveForcesOther
import Order67ThirteenHighTwelveNoEightTenANoTwoActiveNonP

/-! Both non-P external highs are inactive at ten A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_ten_a_external_highs_inactive
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hqp : q ≠ p)
    (hqNotA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hrH : r ∈ H) (hrp : r ≠ p) (hrq : r ≠ q)
    (hrNotA : r ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    (∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G x q) ∧
    (∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G x r) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  by_cases hq : ∃ x ∈ A, Bare G x q
  . obtain ⟨x, hxA, hxq⟩ := hq
    have hrInactive : ∀ y ∈ A, ¬ Bare G y r := by
      intro y hyA hyr
      have hxType := (mem_filter.mp hxA).2
      have hyType := (mem_filter.mp hyA).2
      exact rank_twelve_no_eight_ten_a_no_two_active_non_p c hH hAlpha hSpokes hA10
        hpH hp10 hqH hqp hqNotA hrH hrp hrq hrNotA
        (mem_filter.mp hxA).1 hxType.1 hxType.2 hxq (mem_filter.mp hyA).1 hyType.1 hyType.2 hyr
    have hqInactive := rank_twelve_no_eight_ten_a_one_inactive_forces_other c hH hAlpha hSpokes hA10
      hpH hp10 hrH hrp hrNotA hqH hqp (Ne.symm hrq) hqNotA hvH hv9 hv7 hrInactive
    exact ⟨hqInactive, hrInactive⟩
  . have hqInactive : ∀ x ∈ A, ¬ Bare G x q := by
      intro x hx hxq
      exact hq ⟨x, hx, hxq⟩
    have hrInactive := rank_twelve_no_eight_ten_a_one_inactive_forces_other c hH hAlpha hSpokes hA10
      hpH hp10 hqH hqp hqNotA hrH hrp hrq hrNotA hvH hv9 hv7 hqInactive
    exact ⟨hqInactive, hrInactive⟩

#print axioms rank_twelve_no_eight_ten_a_external_highs_inactive
end Erdos151.Order67
