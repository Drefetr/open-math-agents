import Order67G11BandPoint
import Order67G11CoreBalance
import Order67G11MixedSecant

/-! All incidence sums use the same physical links, retained sets,
critical support and set of vertices with large bare degree. -/
namespace Erdos151.Order67.G11.Band
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical

variable {n s K : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)
    (A : Finset (Fin n)) (L : System)

theorem paired_sum (ok : pairs L = true) (hd : ∀ y, G.degree y ≤ 13) :
    (∑ v, ∑ y ∈ univ.filter (Bare G v), rateOwed L (flag A v) (rate G A L v)
      (bareDegree G v) (bareDegree G y) (highBareContacts G y)) ≤
    ∑ v, ∑ y ∈ univ.filter (Bare G v), price (rate G A L v) (bareDegree G y) := by
  let u v y := rateOwed L (flag A v) (rate G A L v) (bareDegree G v)
    (bareDegree G y) (highBareContacts G y)
  let w v y := price (rate G A L v) (bareDegree G y)
  have hb (v : Fin n) : bareDegree G v ≤ G.degree v := by rw [original_partition]; omega
  have atPair (v y) : u v y + u y v ≤ w v y + w y v :=
    pair_bound ok (flag A v) (flag A y) (hd v) (hb v) (highBareContacts_le G v)
      (hd y) (hb y) (highBareContacts_le G y)
  have sum := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ.filter (Bare G v)) (fun y _ => atPair v y))
  simp only [sum_add_distrib] at sum
  rw [← sum_bare_exchange G u, ← sum_bare_exchange G w] at sum
  unfold u w at sum
  omega

theorem marked_large {J : SimpleGraph (Fin n)} (crit : Critical G J) :
    ∃ v ∈ active J, 9 ≤ (markedNbrs G v ∩ active J).card := by
  obtain ⟨v,hv,large⟩ := crit.large
  refine ⟨v,hv,large.trans ?_⟩
  rw [← J.card_neighborFinset_eq_degree]
  apply card_le_card
  intro y hy
  have h := (J.mem_neighborFinset _ _).mp hy
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,crit.sub h⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [← J.card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨v,(J.mem_neighborFinset _ _).mpr h.symm⟩

theorem ledger (pairsOk : pairs L = true) (marksOk : marks L = true)
    (steps : ∀ f, mixedSteps (L.prices f) = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hs : s ≤ 13) (hc : Erdos151.Order67.highCount G ≤ K)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card)
    (large : ∃ v ∈ A, 9 ≤ (markedNbrs G v ∩ A).card) :
    0 ≤ globalCost L (heavySet G).card A.card +
      (∑ v, rootCharge L K (flag A v) (G.degree v) (bareDegree G v) (highBareContacts G v)
        (strongContactFloorAt n s (G.degree v) (bareDegree G v))) +
      ∑ v, Int.ofNat (mixedCost (L.prices (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (fullLow (G.degree v-bareDegree G v) (X v).I.card (X v).low) (highBareContacts G v)) := by
  have hd (y : Fin n) : G.degree y ≤ 13 := by
    simpa using (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)).trans hs
  have heavy := mul_nonneg (Int.natCast_nonneg L.mu) (heavy_bonus_nonneg G X (heavySet G) h4 cap hs)
  have act := mul_nonneg (Int.natCast_nonneg L.nu) (active_bonus_nonneg G A h4 cap hs hA large)
  have corrections : 0 ≤ globalCost L (heavySet G).card A.card +
      (∑ v, (L.mu * rawCorrection G X v + L.nu * activeCorrection G A s v)) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    rw [mul_add] at heavy act
    unfold globalCost
    rw [add_add_add_comm]
    exact add_nonneg heavy act
  have charge := sum_le_sum (s := univ) (fun v _ =>
    root_le G X A L hd hc hA pairsOk marksOk v (strongContactFloorAt_le_lambdaSum G v h4 cap hs))
  rw [sum_add_distrib] at corrections
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib] at charge
  have flip := paired_sum G A L pairsOk hd
  have marks := flagged_sum_le G X L.prices (flag A) (fun f => mixed_steps_le (steps f)) hd
  omega

#print axioms paired_sum
#print axioms ledger
end Erdos151.Order67.G11.Band
