import Order67ThirteenHighTwelveCycleTenPairedSupports
import Order67ThirteenHighTwelvePrivateCapacitySplit
import Order67ThirteenHighTwelveSelectedEightFourPrivate
import Order67ThirteenHighTwelvePositiveProbeLows
import Order67ThirteenHighTwelveThreeMarksMixedTwoRegularIncidence

/-! A grade-nine root gets an actual cycle support with its same-row low-mask budget. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open LocalEndpoint (Endpoint)
open RankTwelveCrossing (flipBare)
open RankElevenLowIncidence (highMask)
open RankTwelveMask (common_support_low_excess support_mask_card)
open scoped Classical

theorem rank_twelve_exists_realized_cycle_support {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (ha : G.indepNum = 12) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hTwo : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2)
    {x : Fin 67} (hxH : x ∈ H) (hx9 : bareDegree G x = 9) :
    ∃ A : RegularCycleSupport G H (H.filter fun z => spokes G H z = 8) x,
      (∑ l ∈ lows H, ((highMask G H l ∩ A.S).card - 2)) +
        (A.S.filter fun y => spokes G H y = 6).card ≤ 1 := by
  let M := H.filter fun z => spokes G H z = 8
  have hMcard : M.card = 3 := by simpa [M] using hm
  have hOff : spokes G H x ≠ 8 := fun h8 => (by omega : bareDegree G x ≠ 8) (marked_grade h x hxH h8)
  have hx2 := hTwo x hxH hOff
  have hxSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  have hx7 : spokes G H x = 7 := by omega
  obtain ⟨e,hOut,hJ,hWidth,hMarks,hRetained,hDeficit,hRaw,hCross,hOutside⟩ :=
    three_marks_two_regular_nine_seven_root_incidence ctx hH ha h hm hCap hTwo hxH hx9 hx7
  let S := e.J ∩ H
  have hsub : S ⊆ H := inter_subset_right
  have hcard : S.card = 8 := hWidth
  have hMS : M ⊆ S := by
    have he := card_sdiff_add_card_inter M e.J
    rw [inter_comm] at he
    change (M \ e.J).card + e.markCount = M.card at he
    have hZero : (M \ e.J).card = 0 := by omega
    have hMJ : M ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hZero)
    intro z hz
    exact mem_inter.mpr ⟨hMJ hz,filter_subset _ _ hz⟩
  have hMFilter : S.filter (fun z => z ∈ M) = M := by
    ext z
    exact ⟨fun hz => (mem_filter.mp hz).2,fun hz => mem_filter.mpr ⟨hMS hz,hz⟩⟩
  have hCount (z : Fin 67) (_ : z ∈ S) :
      (if spokes G H z = 6 then 1 else 0) ≤ 7-spokes G H z := by
    split <;> omega
  have hSix := sum_le_sum hCount
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hSix
  change (S.filter fun z => spokes G H z = 6).card ≤ e.deficit at hSix
  have hEach (z : Fin 67) (hz : z ∈ S) :
      1 ≤ (if z ∈ M then 1 else 0) + (if bareDegree G z = 9 then 1 else 0) +
        (7-spokes G H z) := by
    by_cases hzM : z ∈ M
    · simp only [hzM,if_true]; omega
    have hzOff : spokes G H z ≠ 8 := fun hz8 => hzM (mem_filter.mpr ⟨hsub hz,hz8⟩)
    have hz2 := hTwo z (hsub hz) hzOff
    have hzSp := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    have hz9 := hCap z (hsub hz)
    simp only [hzM,if_false,zero_add]
    split <;> omega
  have hNine := sum_le_sum hEach
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,hMFilter] at hNine
  simp only [sum_const,smul_eq_mul,mul_one,hcard] at hNine
  change 8 ≤ M.card + (S.filter fun z => bareDegree G z = 9).card + e.deficit at hNine
  have hMass (z : Fin 67) (hz : z ∈ S) :
      7+(if z ∈ M then 1 else 0) ≤ spokes G H z + (7-spokes G H z) := by
    by_cases hmz : z ∈ M
    · simp [hmz,(mem_filter.mp hmz).2]
    · simp only [hmz,if_false,add_zero]; omega
  have hPay := sum_le_sum hMass
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,hMFilter] at hPay
  simp only [sum_const,smul_eq_mul,mul_one,hcard] at hPay
  change 8*7+M.card ≤ (∑ z ∈ S,spokes G H z)+e.deficit at hPay
  have hLow54 : (lows H).card = 54 := by
    simp [lows,card_sdiff_of_subset (subset_univ H),hH]
  have hMask := common_support_low_excess e (Subset.rfl : S ⊆ e.J ∩ H)
  have hBudget :
      (∑ l ∈ lows H, ((highMask G H l ∩ S).card - 2)) +
        (S.filter fun z => spokes G H z = 6).card ≤ 1 := by
    omega
  have hCharge : (∃ z ∈ S, spokes G H z = 6) →
      4 ≤ (highBarePrivateFiber G H x).card ∧
        (∑ z ∈ S, (highBarePrivateFiber G H z).card) +
          2*(∑ z ∈ H \ S, (highBarePrivateFiber G H z).card) ≤ 50 := by
    rintro ⟨z,hz,hz6⟩
    obtain ⟨hLoss,hPrivate⟩ := six_spoke_in_twelve_support_forces_four_private
      ctx hH e hJ hWidth hMarks hxH hRetained hz hz6
    have hO : H \ S ⊆ H \ e.J := by
      intro z hz
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun hzJ => (mem_sdiff.mp hz).2
        (mem_inter.mpr ⟨hzJ,(mem_sdiff.mp hz).1⟩)⟩
    have hSum := selected_spokes_private_capacity e (Subset.rfl : S ⊆ e.J ∩ H) hO
    change (∑ z ∈ S, spokes G H z) + (∑ z ∈ S, (highBarePrivateFiber G H z).card) +
      2*(∑ z ∈ H \ S, (highBarePrivateFiber G H z).card) ≤ 2*(lows H).card+e.lowExcess at hSum
    exact ⟨hPrivate,by rw [hLow54] at hSum; omega⟩
  have hSixAtMost : (S.filter fun z => spokes G H z = 6).card ≤ 1 := by omega
  have hNinesAtLeast : 4 ≤ (S.filter fun z => bareDegree G z = 9).card := by omega
  refine ⟨⟨S,hsub,hMS,hcard,e.independent.mono (by intro z hz; exact (mem_inter.mp hz).1),
    fun hx => hOut (mem_inter.mp hx).1,hSixAtMost,hNinesAtLeast,hCharge⟩,?_⟩
  exact hBudget

#print axioms rank_twelve_exists_realized_cycle_support
end Erdos151.Order67.AfterIsolation
