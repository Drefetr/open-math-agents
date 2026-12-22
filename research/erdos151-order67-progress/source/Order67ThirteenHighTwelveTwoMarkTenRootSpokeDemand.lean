import Order67ThirteenHighTwelveLocalEndpoint

/-! The physical five-plus-two-plus-two support has at least 64 low spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem five_two_two_selected_spokes_at_least_sixty_four
    {G : SimpleGraph (Fin 67)} {H I D C M N : Finset (Fin 67)}
    (e : Endpoint G H I)
    (hSplit : e.J ∩ H = (D ∪ C) ∪ M)
    (hDC : Disjoint D C) (hDM : Disjoint D M) (hCM : Disjoint C M)
    (hD5 : D.card = 5) (hC2 : C.card = 2) (hM2 : M.card = 2)
    (hND : N ⊆ D) (hN4 : 4 ≤ N.card)
    (hDsp : ∀ z ∈ D, 6 ≤ spokes G H z)
    (hNsp : ∀ z ∈ N, 7 ≤ spokes G H z)
    (hCsp : ∀ z ∈ C, 7 ≤ spokes G H z)
    (hMsp : ∀ z ∈ M, 8 ≤ spokes G H z) :
    64 ≤ ∑ z ∈ e.J ∩ H, spokes G H z := by
  have hBoth : Disjoint (D ∪ C) M := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    rcases mem_union.mp hz with hd | hc
    · exact (Finset.disjoint_left.mp hDM) hd hm
    · exact (Finset.disjoint_left.mp hCM) hc hm
  have hEach (z : Fin 67) (hz : z ∈ D) :
      6 + (if z ∈ N then 1 else 0) ≤ spokes G H z := by
    split
    · have hh := hNsp z (by assumption); omega
    · have hh := hDsp z hz; omega
  have hDsum := sum_le_sum hEach
  rw [sum_add_distrib,← sum_filter] at hDsum
  simp only [sum_const,smul_eq_mul,mul_one] at hDsum
  have hFilter : D.filter (fun z => z ∈ N) = N := by
    ext z
    simp only [mem_filter]
    constructor
    · exact And.right
    · intro hz; exact ⟨hND hz,hz⟩
  rw [hFilter,hD5] at hDsum
  have hCsum := sum_le_sum hCsp
  have hMsum := sum_le_sum hMsp
  simp only [sum_const,smul_eq_mul] at hCsum hMsum
  rw [hSplit,sum_union hBoth,sum_union hDC]
  omega

#print axioms five_two_two_selected_spokes_at_least_sixty_four
end Erdos151.Order67.AfterIsolation
