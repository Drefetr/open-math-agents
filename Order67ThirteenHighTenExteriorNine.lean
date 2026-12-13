import Order67ThirteenHighTenEqualityExcessExcludedTerra
import Order67ThirteenHighTenExteriorBudgetOriginal
import Order67ThirteenHighTenExteriorHistogramTerminal
import Order67ThirteenHighTenExteriorPivotFullLedgerTerra

namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph EightExterior
open AtMostFiveHigh (ordinaryContacts)
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open scoped Classical

theorem rank_ten_original_eight_exterior_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13) (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let P := H.filter (Bare G x)
    (∑ y∈P,(bareDegree G y-5))≤25 ∧ bareHighExcess G H (bareRow G x)≤9 := by
  intro H x hx10 hx8 P
  obtain ⟨hb,he⟩ := rank_ten_original_eight_exterior_budget hG hc hn ha x hx10 hx8
  have ne := eight_pivot_high_excess_not_ten hG hc hn ha x hx10 hx8
  exact ⟨hb,Nat.le_of_lt_succ (lt_of_le_of_ne he ne)⟩

#print axioms rank_ten_original_eight_exterior_nine
end Erdos151.Order67.RankTenJoint
