import Order67ThirteenHighTwelveTwoMarkTenRootSpokeDemand
import Order67ThirteenHighTwelveTwoMarkDegreeTwoSpokeBounds

/-! Grades of actual degree-two highs imply the 64-spoke demand. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem five_two_two_selected_grade_spoke_demand
    {G : SimpleGraph (Fin 67)} {H I D C M : Finset (Fin 67)}
    (e : Endpoint G H I)
    (hSplit : e.J ∩ H = (D ∪ C) ∪ M)
    (hDC : Disjoint D C) (hDM : Disjoint D M) (hCM : Disjoint C M)
    (hD5 : D.card = 5) (hC2 : C.card = 2) (hM2 : M.card = 2)
    (hDgrades : ∀ z ∈ D, 8 ≤ bareDegree G z)
    (hDfour : 4 ≤ (D.filter fun z => bareDegree G z = 9).card)
    (hCgrades : ∀ z ∈ C, bareDegree G z = 9)
    (hTwo : ∀ z ∈ D ∪ C, (bareRow G z ∩ H).card = 2)
    (hMsp : ∀ z ∈ M, spokes G H z = 8) :
    64 ≤ ∑ z ∈ e.J ∩ H, spokes G H z := by
  let N := D.filter fun z => bareDegree G z = 9
  have hDsp (z : Fin 67) (hz : z ∈ D) : 6 ≤ spokes G H z :=
    (degree_two_high_spoke_bounds (hTwo z (mem_union_left _ hz))).1 (hDgrades z hz)
  have hNsp (z : Fin 67) (hz : z ∈ N) : 7 ≤ spokes G H z := by
    have hzD := (mem_filter.mp hz).1
    have hz9 := (mem_filter.mp hz).2
    have hh := (degree_two_high_spoke_bounds (hTwo z (mem_union_left _ hzD))).2 hz9
    omega
  have hCsp (z : Fin 67) (hz : z ∈ C) : 7 ≤ spokes G H z := by
    have hh := (degree_two_high_spoke_bounds (hTwo z (mem_union_right _ hz))).2 (hCgrades z hz)
    omega
  have hMsp' (z : Fin 67) (hz : z ∈ M) : 8 ≤ spokes G H z := by rw [hMsp z hz]
  exact five_two_two_selected_spokes_at_least_sixty_four e hSplit hDC hDM hCM hD5 hC2 hM2
    (filter_subset _ _) hDfour hDsp hNsp hCsp hMsp'

#print axioms five_two_two_selected_grade_spoke_demand
end Erdos151.Order67.AfterIsolation
