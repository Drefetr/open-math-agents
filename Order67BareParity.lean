import Order67BareEdges
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The handshaking constraint on ambient bare degrees. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open scoped BigOperators

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The sum of all ambient bare degrees is twice the number of ambient bare edges. -/
theorem even_sum_bareDegree : Even (∑ x : Fin n, bareDegree G x) := by
  classical
  let B : SimpleGraph (Fin n) := {
    Adj := Bare G
    symm.symm := by
      rintro _ _ ⟨h, hNoCommon⟩
      exact ⟨h.symm, fun ⟨w, hb, ha⟩ => hNoCommon ⟨w, ha, hb⟩⟩
    loopless.irrefl := fun _ h => G.irrefl h.1 }
  have hDegree (x) : B.degree x = bareDegree G x := by
    have hNeighbors : B.neighborFinset x = univ.filter (Bare G x) := by
      ext y
      simp [B]
    rw [← B.card_neighborFinset_eq_degree, hNeighbors]
    rfl
  refine ⟨B.edgeFinset.card, ?_⟩
  calc
    (∑ x : Fin n, bareDegree G x) = ∑ x : Fin n, B.degree x := sum_congr rfl (fun x _ => (hDegree x).symm)
    _ = B.edgeFinset.card + B.edgeFinset.card := by rw [B.sum_degrees_eq_twice_card_edges, two_mul]

/-- With an odd number of lows and an even high bare-degree sum, some low falls
short of degree five. In the fourteen-mark case the high sum is `14 * 9`. -/
theorem exists_low_bare_deficit_of_parity {H L : Finset (Fin n)}
    (hPartition : H ∪ L = univ) (hDisjoint : Disjoint H L)
    (hHigh : Even (∑ x ∈ H, bareDegree G x)) (hOdd : Odd L.card)
    (hLow : ∀ x ∈ L, bareDegree G x ≤ 5) : ∃ x ∈ L, bareDegree G x < 5 := by
  classical
  by_contra! hNoDeficit
  have hSum : (∑ x ∈ L, bareDegree G x) = L.card * 5 := by
    calc
      (∑ x ∈ L, bareDegree G x) = ∑ _x ∈ L, 5 :=
        sum_congr rfl (fun x hx => le_antisymm (hLow x hx) (hNoDeficit x hx))
      _ = L.card * 5 := by simp
  have hTotal := even_sum_bareDegree (G := G)
  rw [← hPartition, sum_union hDisjoint, hSum] at hTotal
  obtain ⟨t, ht⟩ := hTotal
  obtain ⟨a, ha⟩ := hHigh
  obtain ⟨b, hb⟩ := hOdd
  omega

/-- A positive even core-degree excess spends at least two units of the low
bare-degree budget. Handshaking makes the total deficit odd. -/
theorem low_bare_budget_with_even_core_excess {H L : Finset (Fin n)}
    (hPartition : H ∪ L = univ) (hDisjoint : Disjoint H L)
    (hHigh : Even (∑ x ∈ H, bareDegree G x)) (hOdd : Odd L.card)
    (coreExcess : Fin n → ℕ) (hEvenExcess : Even (∑ x ∈ L, coreExcess x))
    (hPositive : 0 < ∑ x ∈ L, coreExcess x)
    (hBudget : ∀ x ∈ L, bareDegree G x + coreExcess x ≤ 5) :
    (∑ x ∈ L, bareDegree G x) + 3 ≤ L.card * 5 := by
  classical
  have hSum : (∑ x ∈ L, bareDegree G x) + (∑ x ∈ L, coreExcess x) ≤ L.card * 5 := by
    calc
      _ = ∑ x ∈ L, (bareDegree G x + coreExcess x) := by rw [sum_add_distrib]
      _ ≤ ∑ _x ∈ L, 5 := sum_le_sum hBudget
      _ = _ := by simp
  have hTotal := even_sum_bareDegree (G := G)
  rw [← hPartition, sum_union hDisjoint] at hTotal
  obtain ⟨t, ht⟩ := hTotal
  obtain ⟨a, ha⟩ := hHigh
  obtain ⟨b, hb⟩ := hOdd
  obtain ⟨c, hc⟩ := hEvenExcess
  omega

end Erdos151.Order67
