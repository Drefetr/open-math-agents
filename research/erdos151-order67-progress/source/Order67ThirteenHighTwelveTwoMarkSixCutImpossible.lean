import Order67ThirteenHighTwelveTwoMarkSixCutPositive
import Order67ThirteenHighTwelveTwoMarkDegreeTwoPurity
import Order67ThirteenHighTwelveTwoMarkDegreeTwoPool

/-! Four private lows for each of four omitted roots cannot miss a low-pure eight-high support. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem two_mark_six_cut_missed_pool_impossible {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=12)
    (h : Conclusion G H) (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hm : (H.filter (fun z => spokes G H z=8)).card=2) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hD : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2) (hi : G.IsIndepSet J) :
    let M := H.filter fun z => spokes G H z=8
    let U := H \ M
    let S := J ∩ H
    let A := S \ M
    let O := U \ A
    (∀ t ∈ U, bareContacts G H t=0 → ∃ z ∈ H \ insert t M, bareContacts G H z ≠ 2) →
    S.card=8 → M ⊆ J → (∀ z ∈ A, spokes G H z=7) → (∀ z ∈ O, 2 ≤ bareContacts G A z) →
    4 ≤ (O.filter (fun z => 4 ≤ (privateHighLows G H z).card)).card → False := by
  intro M U S A O hIso hs hMJ hSeven hAll hFour
  have hMH : M ⊆ H := filter_subset _ _
  have hMS : M ⊆ S := fun z hz => mem_inter.mpr ⟨hMJ hz,hMH hz⟩
  have hu : U.card=11 := by change (H \ M).card=11; rw [card_sdiff_of_subset hMH,hH,show M.card=2 from hm]
  have hc : A.card=6 := by change (S \ M).card=6; rw [card_sdiff_of_subset hMS,hs,show M.card=2 from hm]
  have hAU : A ⊆ U := fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).2,(mem_sdiff.mp hz).2⟩
  have hd (z : Fin 67) (hz : z ∈ U) : bareContacts G H z ≤ 2 := hD z (mem_sdiff.mp hz).1
    (fun hb => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hb⟩))
  have hIr (t : Fin 67) (ht : t ∈ U) (hz : bareContacts G H t=0) :
      ∃ z ∈ U.erase t, bareContacts G H z ≠ 2 := by
    obtain ⟨z,hmz,hBad⟩ := hIso t ht hz
    obtain ⟨hzH,hzM⟩ := mem_sdiff.mp hmz
    exact ⟨z,mem_erase.mpr ⟨fun he => hzM (mem_insert.mpr (Or.inl he)),
      mem_sdiff.mpr ⟨hzH,fun hh => hzM (mem_insert_of_mem hh)⟩⟩,hBad⟩
  have hPos := two_mark_six_cut_selected_degrees_positive (H := H) (U := U) (S := A)
    sdiff_subset hAU hu hc hd hAll hIr
  have hPure (z : Fin 67) (hz : z ∈ S) (l : Fin 67) (hl : l ∉ H) (he : G.Adj z l) : Bare G z l := by
    by_cases hzM : z ∈ M
    · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH ha hP (mem_filter.mp hzM).2 hl he
    · have hzA : z ∈ A := mem_sdiff.mpr ⟨hz,hzM⟩
      exact two_mark_seven_spoke_low_pure_of_positive_high_degree ctx hH ha h hm hCap hD
        (mem_inter.mp hz).2 (hSeven z hzA) (hPos z hzA) l hl he
  let P := O.filter (fun z => 4 ≤ (privateHighLows G H z).card)
  have hSub : P ⊆ H \ S := by
    intro z hz
    obtain ⟨hzU,hzA⟩ := mem_sdiff.mp (mem_filter.mp hz).1
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hzU).1,fun hzS => hzA (mem_sdiff.mpr ⟨hzS,(mem_sdiff.mp hzU).2⟩)⟩
  have hSInd : G.IsIndepSet S := hi.mono (by intro z hz; exact (mem_inter.mp hz).1)
  have hBound := pure_eight_support_omitted_private_sum ctx.fourFree ctx.no14 ha.le inter_subset_right hSInd hs hSub hPure
  have hLo := sum_le_sum (s := P) (fun z hz => (show 4 ≤ (privateHighLows G H z).card from (mem_filter.mp hz).2))
  rw [sum_const,smul_eq_mul] at hLo
  change 4 ≤ P.card at hFour
  omega

#print axioms two_mark_six_cut_missed_pool_impossible
end Erdos151.Order67.AfterIsolation
