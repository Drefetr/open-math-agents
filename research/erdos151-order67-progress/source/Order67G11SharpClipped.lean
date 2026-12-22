import Order67G11SharpPairs
import Order67G11SmallLinks

/-! The top stage combines the stronger small-link bounds with the exact
high-pair partition. The same number r of ordered high-high marked edges
contributes four units on the all-root side and costs two on the high side. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

theorem sharp_clipped_lower (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13) :
    ∃ r : Nat,
      (-(4 * (contactPairBudget G : Int)) + 4*r ≤
        ∑ v, allContactAt 67 13 (G.degree v) (bareDegree G v) (highBareContacts G v)
          (sharpLow (G.degree v-bareDegree G v) (X v).I.card (X v).low)) ∧
      (-(4 * (contactPairBudget G : Int)) - 2*r ≤
        ∑ v, highContactAt 67 13 16 (G.degree v) (bareDegree G v) (highBareContacts G v)) := by
  obtain ⟨ha,hh⟩ := sharp_clipped_budgets G X
    (fun v => by simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v))
  exact ⟨(markedHighPairs G).card,clipped_lower_from_budgets G X _
    (fun v => sharp_low_le (X v)) 16 (markedHighPairs G).card
    (fun v => strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl) ha hh⟩

#print axioms sharp_clipped_lower

end Erdos151.Order67.G11
