import Order67ThirteenHighTwelveTwoMarkTenRootSixSelectedNine
import Order67ThirteenHighTwelveTwoMarkTenRootGradeSpokeDemand
import Order67ThirteenHighTwelveTwoMarkTenCapacity

/-! The physical five-plus-two-plus-two terminal contradicts private fibres. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_hub_ten_root_saturated_endpoint_impossible
    {G : SimpleGraph (Fin 67)} {H I D E C M : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (e : Endpoint G H I)
    (hn : e.J.card = 12) (hw : e.width = 9) (hRaw : 93 ≤ e.raw) (hEx : e.lowExcess ≤ 1)
    (hSplit : e.J ∩ H = (D ∪ E) ∪ M)
    (hDE : Disjoint D E) (hDM : Disjoint D M) (hEM : Disjoint E M)
    (hD5 : D.card = 5) (hE2 : E.card = 2) (hM2 : M.card = 2)
    (hC4 : C.card = 4) (hCH : C ⊆ H) (hE : E = (e.J ∩ H) ∩ C)
    (hDcap : ∀ z ∈ D, bareDegree G z ≤ 9)
    (hC9 : ∀ z ∈ C, bareDegree G z = 9)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hMsp : ∀ z ∈ M, spokes G H z = 8)
    (hTwo : ∀ z ∈ D ∪ C, (bareRow G z ∩ H).card = 2)
    (hPrivate : ∀ z ∈ D ∪ C, bareDegree G z = 9 → 5 ≤ (highBarePrivateFiber G H z).card) : False := by
  let P := D ∪ E
  let N := P.filter fun z => bareDegree G z = 9
  let O := C \ e.J
  have hEsub : E ⊆ C := by rw [hE]; exact inter_subset_right
  have hDsub : D ⊆ e.J ∩ H := by
    rw [hSplit]
    exact (subset_union_left : D ⊆ D ∪ E).trans subset_union_left
  have hEsel : E ⊆ e.J ∩ H := by rw [hE]; exact inter_subset_left
  have hPsel : P ⊆ e.J ∩ H := union_subset hDsub hEsel
  have hP7 : P.card = 7 := by
    change (D ∪ E).card = 7
    rw [card_union_of_disjoint hDE,hD5,hE2]
  have hPM : Disjoint P M := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    rcases mem_union.mp hz with hd | he
    · exact (Finset.disjoint_left.mp hDM) hd hm
    · exact (Finset.disjoint_left.mp hEM) he hm
  have hPcap (z : Fin 67) (hz : z ∈ P) : bareDegree G z ≤ 9 := by
    rcases mem_union.mp hz with hd | he
    · exact hDcap z hd
    · have hh := hC9 z (hEsub he); omega
  have hN6 : 6 ≤ N.card := width_nine_raw_ninety_three_six_grade_nines ctx e hn hw hSplit hPM hP7 hM2 hPcap hMcap hRaw
  have hP8 := width_nine_raw_ninety_three_selected_at_least_eight ctx e hn hw hSplit hPM hP7 hM2 hPcap hMcap hRaw
  have hDfour : 4 ≤ (D.filter fun z => bareDegree G z = 9).card :=
    (two_parts_six_grade_nines hDE hD5 hE2 (by simpa [N,P] using hN6)).1
  have hDgrades (z : Fin 67) (hz : z ∈ D) : 8 ≤ bareDegree G z := hP8 z (mem_union_left _ hz)
  have hEgrades (z : Fin 67) (hz : z ∈ E) : bareDegree G z = 9 := hC9 z (hEsub hz)
  have hTwoDE (z : Fin 67) (hz : z ∈ D ∪ E) : (bareRow G z ∩ H).card = 2 := by
    rcases mem_union.mp hz with hd | he
    · exact hTwo z (mem_union_left _ hd)
    · exact hTwo z (mem_union_right _ (hEsub he))
  have hDemand := five_two_two_selected_grade_spoke_demand e hSplit hDE hDM hEM hD5 hE2 hM2
    hDgrades hDfour hEgrades hTwoDE hMsp
  have hNsub : N ⊆ e.J ∩ H := (filter_subset _ _).trans hPsel
  have hOsub : O ⊆ H \ e.J := by
    intro z hz
    obtain ⟨hzC,hzOut⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨hCH hzC,hzOut⟩
  have hInter : C ∩ e.J = E := by
    ext z
    simp only [hE,mem_inter]
    constructor
    · rintro ⟨hzC,hzJ⟩
      exact ⟨⟨hzJ,hCH hzC⟩,hzC⟩
    · rintro ⟨⟨hzJ,_⟩,hzC⟩
      exact ⟨hzC,hzJ⟩
  have hO2 : 2 ≤ O.card := by
    have hh := card_sdiff_add_card_inter C e.J
    change O.card + (C ∩ e.J).card = C.card at hh
    rw [hInter,hE2,hC4] at hh
    omega
  have hNpriv (z : Fin 67) (hz : z ∈ N) : 5 ≤ (highBarePrivateFiber G H z).card := by
    obtain ⟨hzP,hz9⟩ := mem_filter.mp hz
    rcases mem_union.mp hzP with hd | he
    · exact hPrivate z (mem_union_left _ hd) hz9
    · exact hPrivate z (mem_union_right _ (hEsub he)) hz9
  have hOpriv (z : Fin 67) (hz : z ∈ O) : 5 ≤ (highBarePrivateFiber G H z).card := by
    have hzC := (mem_sdiff.mp hz).1
    exact hPrivate z (mem_union_right _ hzC) (hC9 z hzC)
  exact two_mark_ten_endpoint_capacity_impossible e hH hNsub hN6 hOsub hO2 hNpriv hOpriv hDemand hEx

#print axioms two_hub_ten_root_saturated_endpoint_impossible
end Erdos151.Order67.AfterIsolation
