import Order67G11ForkDouble
import Order67G11TwentyFivePhysical
import Order67G11TwentyFiveRequirements

namespace Erdos151.Order67.G11.Frontier.Transfer.Fork
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core TwentyFive
open scoped Classical

variable {G : SimpleGraph (Fin 67)}

theorem five_live (hd : ∀ z, G.degree z ≤ 13) :
    (five G).card + (densePool G univ).card ≤ (live G univ).card ∧
    (live G univ).card + poolExcess G ≤
      (five G).card + (densePool G univ).card + poolShortfall G := by
  have cost := sum_le_sum (s:=live G univ) (fun v _ => show
      (if bareDegree G v = 5 then 1 else 0) +
      (if 9 ≤ G.degree v - bareDegree G v then 1 else 0) ≤ 1 by
        have := hd v; split_ifs <;> omega)
  have cover := sum_le_sum (s:=live G univ) (fun v hv => show
      1 + (G.degree v - bareDegree G v - 8) ≤
      (if bareDegree G v = 5 then 1 else 0) +
      (if 9 ≤ G.degree v - bareDegree G v then 1 else 0) + (5 - bareDegree G v) by
        have := hd v; have := live_low hd hv; split_ifs <;> omega)
  rw [Flow.dense_sum]
  simp only [five, poolShortfall, poolExcess, card_filter, sum_add_distrib,
    sum_const, smul_eq_mul, mul_one] at cost cover ⊢
  exact ⟨cost,cover⟩

theorem middle (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (ne : (live G univ).Nonempty) (lo : 15 < poolExcess G)
    (hi : poolExcess G ≤ 27)
    (first : TwentyThree.Satisfied G X reqM0.row) :
    TwentyThree.Satisfied G X ⟨200,282,267,324,528,790758⟩ := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have tn := (live_minimum_eight ne).1
  have ed := (pool_caps G hd ne).2.2.1
  have min := Flow.excess_cap hd
  have eq := pool_add G
  simp only [TwentyThree.Satisfied, Requirement.row, TwentyThree.Requirement.evaluate, reqM0] at first ⊢
  by_cases paid : 378 + 21 * poolExcess G ≤
      10 * poolEnergy G + 12 * (densePool G univ).card + 12 * poolShortfall G
  · omega
  obtain ⟨side,pass⟩ := five_live hd
  have small : (live G univ).card ≤ 31 := by omega
  have enough : 4*(live G univ).card + poolExcess G < 12*(five G).card := by omega
  have many : 4*(densePool G univ).card + poolExcess G < 8*(five G).card := by omega
  rcases double h4 cap X small (by omega) many (.inr enough) with h | ⟨h,p⟩ <;> omega

theorem early (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (ne : (live G univ).Nonempty) (lo : 15 < poolExcess G)
    (hi : poolExcess G ≤ 27)
    (small : (live G univ).card ≤ 31)
    (first : TwentyThree.Satisfied G X reqM0.row) :
    TwentyThree.Satisfied G X ⟨400,432,633,684,1092,1579248⟩ := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have tn := (live_minimum_eight ne).1
  have ed := (pool_caps G hd ne).2.2.1
  have min := Flow.excess_cap hd
  have eq := pool_add G
  simp only [TwentyThree.Satisfied, Requirement.row, TwentyThree.Requirement.evaluate, reqM0] at first ⊢
  by_cases paid : 8*(live G univ).card + 11*poolExcess G ≤
      12 * (densePool G univ).card + 12 * poolShortfall G
  · omega
  obtain ⟨side,pass⟩ := five_live hd
  have enough : 4*(live G univ).card + poolExcess G < 12*(five G).card := by omega
  have many : 4*(densePool G univ).card + poolExcess G < 8*(five G).card := by omega
  rcases double h4 cap X small (by omega) many (.inr enough) with h | ⟨h,p⟩ <;> omega

theorem late (X : ∀ v, SharedRoot G v 13)
    (many : 32 ≤ (live G univ).card)
    (first : TwentyThree.Satisfied G X reqM0.row) :
    TwentyThree.Satisfied G X ⟨100,180,111,144,246,396540⟩ := by
  have eq := pool_add G
  simp only [TwentyThree.Satisfied, Requirement.row, TwentyThree.Requirement.evaluate, reqM0] at first ⊢
  omega

#print axioms early
#print axioms late
#print axioms middle
end Erdos151.Order67.G11.Frontier.Transfer.Fork
