import Order67G11FlagPoint
import Order67G11FlagTests
import Order67G11MixedBare
import Order67G11MixedSecant

/-! Source-dependent prices. The active set is fixed across the two
orientations of every bare edge and every marked incidence. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n : Nat} (G : SimpleGraph (Fin n))

theorem flag_bare_sum (R : Bool → Quotes) (F : Fin n → Bool)
    (pairs : flagPairs R = true) (hd : ∀ y, G.degree y ≤ 13) :
    let q v := chosenQuotes (R (F v)) (G.degree v) (bareDegree G v) (highBareContacts G v)
    (∑ v, ∑ y ∈ univ.filter (Bare G v),
      mixedOwed (q v) (bareDegree G v) (bareDegree G y) (highBareContacts G y)) ≤
      ∑ v, ((highBareContacts G v : Int)*(q v).upperH +
        Int.ofNat (bareDegree G v-highBareContacts G v)*(q v).upperL) := by
  intro q
  let f (v y : Fin n) := mixedOwed (q v) (bareDegree G v) (bareDegree G y) (highBareContacts G y)
  let g (v y : Fin n) := mixedPaid (q v) (bareDegree G y)
  have hb (v : Fin n) : bareDegree G v ≤ G.degree v := by
    have := original_partition G v
    omega
  have per (v y : Fin n) : f v y + f y v ≤ g v y + g y v :=
    flag_pairs_le pairs (F v) (F y) (hd v) (hb v) (highBareContacts_le G v)
      (hd y) (hb y) (highBareContacts_le G y)
  have h := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ.filter (Bare G v)) (fun y _ => per v y))
  simp only [sum_add_distrib] at h
  rw [← sum_bare_exchange G f,← sum_bare_exchange G g] at h
  simp only [g,mixed_paid_sum] at h
  unfold f at h
  omega

theorem flag_ledger_nonneg {s K : Nat} (X : ∀ v, SharedRoot G v s) (A : Finset (Fin n))
    (R : Bool → Quotes) (I : Supplements) (P : Bool → MarkLedger)
    (pairs : flagPairs R = true) (marks : flagMarks R I P = true)
    (steps : ∀ f, mixedSteps (P f) = true)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hs : s ≤ 13) (hc : Erdos151.Order67.highCount G ≤ K)
    (hA : ∀ v ∈ A, 8 ≤ (markedNbrs G v ∩ A).card) :
    0 ≤ (∑ v, (rootQuote (chosenQuotes (R (flag A v)) (G.degree v)
        (bareDegree G v) (highBareContacts G v)) K (G.degree v) (bareDegree G v)
        (highBareContacts G v) (strongContactFloorAt n s (G.degree v) (bareDegree G v)) +
        Int.ofNat (if flag A v then (G.degree v-bareDegree G v-8) *
          chosenExtra I (G.degree v) (bareDegree G v) (highBareContacts G v) else 0))) +
      ∑ v, Int.ofNat (mixedCost (P (flag A v)) (G.degree v) (bareDegree G v) (X v).I.card
        (fullLow (G.degree v-bareDegree G v) (X v).I.card (X v).low) (highBareContacts G v)) := by
  have hd (v : Fin n) : G.degree v ≤ 13 := by
    simpa using (cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)).trans hs
  have charge := flag_sum_nonneg G X A (fun f => chosenQuotes (R f)) (chosenExtra I) P
    h4 cap hs hc hA (flag_bare_sum G R (flag A) pairs hd) (flag_marks_le marks)
  exact charge.trans (add_le_add le_rfl
    (flagged_sum_le G X P (flag A) (fun f => mixed_steps_le (steps f)) hd))

#print axioms flag_ledger_nonneg
end Erdos151.Order67.G11
