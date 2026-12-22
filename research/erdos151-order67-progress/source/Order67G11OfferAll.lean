import Order67G11OfferLink
import Order67G11HighPoint
import Order67G11CoreCharge

/-! Use the actual marked high pairs to reduce the all-root clipping cost. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

theorem full_all_nonneg {n s K : Nat} (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hs : s ≤ 13) (hc : Erdos151.Order67.highCount G ≤ K) :
    0 ≤ ∑ v, (allContactAt n s (G.degree v) (bareDegree G v) (highBareContacts G v)
      (fullLow (G.degree v-bareDegree G v) (X v).I.card (X v).low) +
      Int.ofNat (if 6 ≤ bareDegree G v then 4*(K-1-markedHighContacts G v) else 0)) := by
  have hd (y : Fin n) : G.degree y ≤ 13 := by
    simpa using (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 y)).trans hs
  obtain ⟨a,b⟩ := sharp_clipped_budgets G X hd
  have low := (clipped_lower_from_budgets G X _ (fun v => full_low_le (X v))
    16 (markedHighPairs G).card (fun v => strongContactFloorAt_le_lambdaSum G v h4 cap hs) a b).1
  have bound : contactPairBudget G ≤
      (∑ v ∈ highSet G, (K-1-markedHighContacts G v)) + (markedHighPairs G).card := by
    rw [card_markedHighPairs,← sum_add_distrib]
    have h : (highSet G).card ≤ K := hc
    have size : contactPairBudget G ≤ ∑ _v ∈ highSet G, (K-1) := by
      rw [sum_const,smul_eq_mul,contactPairBudget]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)
    exact size.trans (sum_le_sum fun v _ =>
      show K-1 ≤ K-1-markedHighContacts G v + markedHighContacts G v by omega)
  have adjust : (∑ v, (if 6 ≤ bareDegree G v then 4*(K-1-markedHighContacts G v) else 0)) =
      4 * ∑ v ∈ highSet G, (K-1-markedHighContacts G v) := by
    rw [← sum_filter,← mul_sum]
    rfl
  rw [sum_add_distrib]
  simp only [Int.ofNat_eq_natCast, ← Nat.cast_sum]
  rw [adjust]
  omega

#print axioms full_all_nonneg
end Erdos151.Order67.G11
