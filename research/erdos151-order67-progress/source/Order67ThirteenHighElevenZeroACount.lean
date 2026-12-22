import Order67ThirteenHighElevenZeroAllAComplete
import Order67ThirteenHighElevenZeroTwelveANonzero
import Order67ThirteenHighElevenZeroTwelveAZeroEdge

/-! At most eleven grade-nine, seven-spoke highs occur in the zero-isolate case. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_zero_eights_a_count_le_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) :
    (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card ≤ 11 := by
  let A := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)
  have hSub : A ⊆ H := filter_subset _ _
  have hCap := card_le_card hSub
  by_contra! h
  change 11 < A.card at h
  by_cases hFull : A.card = 13
  · have hA : A = H := eq_of_subset_of_card_le hSub (by rw [hH,hFull])
    apply rank_eleven_all_a_impossible c hH hAlpha
    intro x hx
    have hm : x ∈ A := hA.symm ▸ hx
    exact (mem_filter.mp hm).2
  · have hA12 : A.card = 12 := by omega
    have hC : (H \ A).card = 1 := by rw [card_sdiff_of_subset hSub,hH,hA12]
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (H \ A).card by omega)
    obtain ⟨hzH,hzNot⟩ := mem_sdiff.mp hz
    have hErase : A = H.erase z := eq_of_subset_of_card_le
      (fun x hx => mem_erase.mpr ⟨fun he => hzNot (he ▸ hx),hSub hx⟩) (by
        rw [card_erase_of_mem hzH,hH,hA12])
    have hA (x : Fin 67) (hx : x ∈ H.erase z) : bareDegree G x = 9 ∧ spokes G H x = 7 := by
      have hm : x ∈ A := hErase.symm ▸ hx
      exact (mem_filter.mp hm).2
    by_cases hzZero : bareContacts G H z = 0
    · exact rank_eleven_zero_eights_twelve_a_no_isolated_exception c hH hAlpha hZero hzH hA hzZero
    · exact rank_eleven_twelve_a_nonzero_exception_impossible c hH hAlpha hZero hzH hA
        (fun hp => hzNot (mem_filter.mpr ⟨hzH,hp⟩)) (by omega)

#print axioms rank_eleven_zero_eights_a_count_le_eleven
end Erdos151.Order67
