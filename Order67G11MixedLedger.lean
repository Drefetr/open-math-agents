import Order67G11MixedBare
import Order67G11MixedRoot
import Order67G11MixedSecant

/-! Add the charges for all bare and marked incidences. Both sums use
the chosen saturated links and the same marked-neighbour embeddings. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

theorem mixed_ledger_nonneg {n s K : Nat} (G : SimpleGraph (Fin n))
    (X : ∀ v, SharedRoot G v s) (R : Quotes) (P : MarkLedger)
    (pairs : mixedPairs R = true) (marks : mixedMarks R P = true) (steps : mixedSteps P = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hs : s ≤ 13) (hc : Erdos151.Order67.highCount G ≤ K) :
    0 ≤ (∑ v, rootQuote (chosenQuotes R (G.degree v) (bareDegree G v) (highBareContacts G v))
      K (G.degree v) (bareDegree G v) (highBareContacts G v)
      (strongContactFloorAt n s (G.degree v) (bareDegree G v))) +
      ∑ v, Int.ofNat (mixedCost P (G.degree v) (bareDegree G v) (X v).I.card
        (fullLow (G.degree v-bareDegree G v) (X v).I.card (X v).low) (highBareContacts G v)) := by
  have hd (v : Fin n) : G.degree v ≤ 13 := by
    simpa using (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)).trans hs
  have charge := mixed_sum_nonneg G X (chosenQuotes R) P h4 cap hs hc (mixed_bare_sum G R pairs hd)
    (mixed_marked_le marks)
  obtain ⟨mono,sec⟩ := mixed_price_properties P (mixed_steps_le steps)
  exact charge.trans (add_le_add le_rfl (mixed_sum_le G X P mono sec hd))

#print axioms mixed_ledger_nonneg
end Erdos151.Order67.G11
