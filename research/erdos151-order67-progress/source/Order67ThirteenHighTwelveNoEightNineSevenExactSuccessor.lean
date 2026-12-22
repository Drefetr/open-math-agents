import Order67ThirteenHighTwelveNoEightNineSevenLocalTenAException

/-! The exact remaining alternatives for a (9,7) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_nine_seven_exact_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    (∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ (bareRow G v ∩ H) ⊆ J ∧
      5 ≤ bareContacts G (J \ H) v ∧ 7 ≤ bareContacts G J v) ∨
    (∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 10 ∧
      (I ∩ H).card = 4 ∧ (bareRow G v ∩ H) ⊆ I ∧
      6 ≤ bareContacts G (I \ H) v ∧ 8 ≤ bareContacts G I v ∧
      ((I ∩ H).filter (fun x => bareDegree G x = 10)).card = 3 ∧
      (∀ x ∈ (I ∩ H).filter (fun x => bareDegree G x = 10), spokes G H x = 5) ∧
      (∀ x ∈ (I ∩ H).filter (fun x => bareDegree G x ≠ 10),
        bareDegree G x = 9 ∧ (spokes G H x = 6 ∨ spokes G H x = 7)) ∧
      (∀ d ∈ (I ∩ H).filter (fun x => bareDegree G x ≠ 10), spokes G H d = 6 →
        ∀ y ∈ H \ I, y ≠ v → bareContacts G (I ∩ H) y = 2) ∧
      (∀ a ∈ (I ∩ H).filter (fun x => bareDegree G x ≠ 10), spokes G H a = 7 →
        ((H \ (I ∩ H)).filter (fun y => bareContacts G (I ∩ H) y = 1)).card = 1)) := by
  rcases rank_twelve_no_eight_nine_seven_successor_dichotomy c hH hAlpha hSpokes hvH hv9 hv7 with hTen | hEleven
  . obtain ⟨ I, hI, hLocal, hI10, hWidth, hKeep, hRet, hTotal ⟩ := hTen
    have hProfile := rank_twelve_no_eight_nine_seven_local_ten_remaining_profile c hH hAlpha hSpokes
      hvH hv9 hv7 hI hLocal hI10 hWidth hKeep hRet hTotal
    refine Or.inr ⟨ I, hI, hLocal, hI10, hWidth, hKeep, hRet, hTotal, hProfile.1, hProfile.2.1, hProfile.2.2.1, ?_, ?_ ⟩
    . intro d hd hd6 y hy hyv
      have hdT := (mem_filter.mp hd).1
      have hdI := (mem_inter.mp hdT).1
      have hdH := (mem_inter.mp hdT).2
      have hd9 := (hProfile.2.2.1 d hd).1
      exact rank_twelve_no_eight_nine_seven_local_ten_d_crossings c hH hAlpha hSpokes
        hvH hI hLocal hI10 hWidth hRet hTotal hdI hdH hd9 hd6 (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 hyv
    . intro a ha ha7
      have haT := (mem_filter.mp ha).1
      have haI := (mem_inter.mp haT).1
      have haH := (mem_inter.mp haT).2
      have ha9 := (hProfile.2.2.1 a ha).1
      exact rank_twelve_no_eight_nine_seven_local_ten_a_unique_singleton c hH hAlpha hSpokes
        hvH hv9 hv7 hI hLocal hI10 hWidth hKeep hRet hTotal haI haH ha9 ha7
  . exact Or.inl hEleven

#print axioms rank_twelve_no_eight_nine_seven_exact_successor
end Erdos151.Order67
