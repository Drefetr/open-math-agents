import Order67ThirteenHighTwelveTwoMarkLastOmittedDegree

/-! Four selected grade-nine roots, each of degree two, reach at least four omitted highs
when every reached high has bare high degree at most two. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem two_mark_four_roots_reach_four {G : SimpleGraph (Fin 67)} {H O B : Finset (Fin 67)}
    (hBH : B ⊆ H) (hB : 4 ≤ B.card) (hSend : ∀ z ∈ B, bareContacts G O z=2)
    (hNext : ∀ y ∈ O, 0 < bareContacts G B y → bareContacts G H y ≤ 2) :
    let R := O.filter (fun y => 0 < bareContacts G B y)
    4 ≤ R.card ∧ ∀ y ∈ R, bareContacts G H y ≤ 2 := by
  intro R
  have hC (y : Fin 67) (hy : y ∈ O) :
      bareContacts G B y ≤ if 0 < bareContacts G B y then 2 else 0 := by
    split
    next hp => exact (card_le_card (filter_subset_filter (Bare G y) hBH)).trans (hNext y hy hp)
    next hz => omega
  have hTot := sum_le_sum hC
  rw [← sum_filter,sum_const,smul_eq_mul,sum_bareContacts_comm,sum_congr rfl hSend,sum_const,smul_eq_mul] at hTot
  change B.card*2 ≤ R.card*2 at hTot
  exact ⟨by omega,fun y hy => hNext y (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩

#print axioms two_mark_four_roots_reach_four
end Erdos151.Order67.AfterIsolation
