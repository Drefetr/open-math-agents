import Order67Generalisation12RawHigh

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped BigOperators Classical

open Classical in
noncomputable def contactLambdaSum2 {n : Nat} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) : Nat :=
  ∑ p ∈ clipPairs G R, contactLambda2 G p.1 p.2

noncomputable def contactPairBudget {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  (highSet G).card * ((highSet G).card - 1)

private theorem filter_high_bare_symm {n : Nat} (G : SimpleGraph (Fin n)) (y : Fin n) :
    ((highSet G).filter fun v => Bare G v y).card = highBareContacts G y := by
  classical
  unfold highBareContacts
  congr 1
  ext v
  simp only [Finset.mem_filter]
  have symm (a b : Fin n) (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨w, hwb, hwa⟩ => h.2 ⟨w, hwa, hwb⟩⟩
  exact ⟨fun ⟨hh,hb⟩ => ⟨hh,symm v y hb⟩, fun ⟨hh,hb⟩ => ⟨hh,symm y v hb⟩⟩

/-- Doubled W, in the scan's t and high-indicator coordinates. -/
noncomputable def contactW2 {n : Nat} (G : SimpleGraph (Fin n)) : Nat := by
  classical
  exact 2 * ((∑ y : Fin n, highBareContacts G y * (highBareContacts G y - 1)) +
    2 * (bareHighPairs G).card)

theorem contactW2_eq_scan {n : Nat} (G : SimpleGraph (Fin n)) :
    contactW2 G = 2 * ∑ y : Fin n,
      highBareContacts G y * (highBareContacts G y - 1 +
        if 6 ≤ bareDegree G y then 2 else 0) := by
  classical
  unfold contactW2
  rw [card_bareHighPairs, Finset.mul_sum]
  have he (y : Fin n) :
      highBareContacts G y * (highBareContacts G y - 1 +
        if 6 ≤ bareDegree G y then 2 else 0) =
      highBareContacts G y * (highBareContacts G y - 1) +
        2 * (if 6 ≤ bareDegree G y then highBareContacts G y else 0) := by
    rw [Nat.mul_add]
    split <;> simp [Nat.mul_comm]
  simp_rw [he]
  rw [Finset.sum_add_distrib]

open Classical in
noncomputable def contactAllBudget2 {n : Nat} (G : SimpleGraph (Fin n))
    (F : (y : Fin n) → SimpleGraph {v // v ∈ markedNbrs G y}) : Nat :=
  2 * (∑ y : Fin n, ((G.degree y - 1) * bareDegree G y +
      ((markedNbrs G y).card.choose 2 - (F y).edgeFinset.card)))

open Classical in
noncomputable def contactHighBudget2 {n : Nat} (G : SimpleGraph (Fin n)) (s : Nat) : Nat :=
  2 * ((∑ y : Fin n, highBareContacts G y * (bareDegree G y - 1)) +
      (∑ v ∈ highSet G, (markedNbrs G v).card * (s - 2)))

open Classical in
theorem clipped_all_budget {n : Nat} (G : SimpleGraph (Fin n))
    (F : (y : Fin n) → SimpleGraph {v // v ∈ markedNbrs G y})
    (hT : ∀ y, (F y).CliqueFree 3)
    (hExt : ∀ y a b, G.Adj a.val b.val → (F y).Adj a b) :
    contactLambdaSum2 G univ + contactW2 G ≤
      contactAllBudget2 G F + 4 * contactPairBudget G := by
  classical
  have hc := clip_actual_high_budget G univ (Finset.subset_univ (highSet G))
  simp_rw [filter_high_bare_symm] at hc
  exact hc.trans (Nat.add_le_add_right (raw_all_le G F hT hExt) _)

open Classical in
theorem clipped_high_budget {n : Nat} (G : SimpleGraph (Fin n))
    (s : Nat) (hd : ∀ y, G.degree y ≤ s) :
    contactLambdaSum2 G (highSet G) + contactW2 G ≤
      contactHighBudget2 G s + 4 * contactPairBudget G := by
  classical
  have hc := clip_actual_high_budget G (highSet G) (show highSet G ⊆ highSet G from fun _ h => h)
  simp_rw [filter_high_bare_symm] at hc
  exact hc.trans (Nat.add_le_add_right (raw_high_le G s hd) _)

open Classical in
theorem contact_floor_sum_le {n : Nat} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) (L : Fin n → Nat)
    (hL : ∀ v ∈ R, L v ≤ ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    (∑ v ∈ R, L v) ≤ contactLambdaSum2 G R := by
  classical
  unfold contactLambdaSum2
  rw [clip_pairs_sum_eq_nested]
  exact Finset.sum_le_sum fun v hv => by
    simpa only [cover_outsiders_eq_outsiderSet] using hL v hv

private theorem score_from_clipped_nat {L clip W raw P : Nat} (hl : L ≤ clip)
    (hc : clip + W ≤ raw + 4 * P) :
    -(4 * (P : Int)) ≤ (raw : Int) - L - W := by omega

open Classical in
/-- Both signed doubled contact scores from the same graph and the same links
used by the child argument. Only the local floor input remains at this interface;
use ChargeLower.contactFloor_le_lambdaSum at the order-67 stages. -/
theorem doubled_contact_score_bounds {n : Nat} (G : SimpleGraph (Fin n))
    (s : Nat) (hd : ∀ y, G.degree y ≤ s)
    (F : (y : Fin n) → SimpleGraph {v // v ∈ markedNbrs G y})
    (hT : ∀ y, (F y).CliqueFree 3)
    (hExt : ∀ y a b, G.Adj a.val b.val → (F y).Adj a b)
    (L : Fin n → Nat)
    (hL : ∀ v, L v ≤ ∑ x ∈ coverOutsiders G v, contactLambda2 G v x) :
    (-(4 * (contactPairBudget G : Int)) ≤
      (contactAllBudget2 G F : Int) - (∑ v, L v) - contactW2 G) ∧
    (-(4 * (contactPairBudget G : Int)) ≤
      (contactHighBudget2 G s : Int) - (∑ v ∈ highSet G, L v) - contactW2 G) := by
  exact ⟨score_from_clipped_nat (contact_floor_sum_le G univ L fun v _ => hL v)
      (clipped_all_budget G F hT hExt),
    score_from_clipped_nat (contact_floor_sum_le G (highSet G) L fun v _ => hL v)
      (clipped_high_budget G s hd)⟩

#print axioms contactW2_eq_scan
#print axioms clipped_all_budget
#print axioms clipped_high_budget
#print axioms doubled_contact_score_bounds
end Erdos151.Order67.G12
