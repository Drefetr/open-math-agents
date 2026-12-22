import Order67ThirteenHighTwelveRegularRootPrivateLowFiber
import Order67ThirteenHighTwelveThreeMarksNineSevenPure
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! Every eight-high set containing the marks misses at least fifteen lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open RankTwelveCrossing (flipBare)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem three_marks_universal_fifteen_low_reservoir
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (S : Finset (Fin 67)) (hSsub : S ⊆ H) (hScard : S.card = 8)
    (hMarks : H.filter (fun z => spokes G H z = 8) ⊆ S) :
    let D := (lows H).filter fun l => bareContacts G S l = 0
    15 ≤ D.card ∧ ∀ l ∈ D, ∀ y ∈ S, ¬ G.Adj y l := by
  let R := H \ S
  let D := (lows H).filter fun l => bareContacts G S l = 0
  have hRcard : R.card = 5 := by
    change (H \ S).card = 5
    rw [card_sdiff_of_subset hSsub,hH,hScard]
  have hPrivate (x : Fin 67) (hx : x ∈ R) : 3 ≤ (highBarePrivateFiber G H x).card := by
    have hxH := (mem_sdiff.mp hx).1
    have hxS := (mem_sdiff.mp hx).2
    have hx8 : spokes G H x ≠ 8 := fun hh => hxS (hMarks (mem_filter.mpr ⟨hxH,hh⟩))
    exact regular_root_three_private_lows ctx hH hAlpha h hm hRows hxH hx8
  have hSub (x : Fin 67) (hx : x ∈ R) : highBarePrivateFiber G H x ⊆ D := by
    intro l hl
    obtain ⟨hlLow,hxBare,hUnique⟩ := mem_filter.mp hl
    have hz : bareContacts G S l = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyS := (mem_filter.mp hy).1
      have hlBare := (mem_filter.mp hy).2
      have hyEq : y = x := hUnique y (hSsub hyS) (flipBare hlBare)
      exact (mem_sdiff.mp hx).2 (hyEq ▸ hyS)
    exact mem_filter.mpr ⟨hlLow,hz⟩
  have hDis : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      Disjoint (highBarePrivateFiber G H x) (highBarePrivateFiber G H y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    obtain ⟨_,_,hUnique⟩ := mem_filter.mp hlx
    obtain ⟨_,hyBare,_⟩ := mem_filter.mp hly
    exact hxy (hUnique y (mem_sdiff.mp hy).1 hyBare).symm
  have hUnionSub : R.biUnion (highBarePrivateFiber G H) ⊆ D := by
    intro l hl
    obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp hl
    exact hSub x hx hxl
  have hUnionCard : 15 ≤ (R.biUnion (highBarePrivateFiber G H)).card := by
    rw [card_biUnion hDis]
    have hh := sum_le_sum hPrivate
    have hs : (∑ _x ∈ R, (3 : Nat)) = 15 := by simp [hRcard]
    rw [hs] at hh
    exact hh
  have hCard : 15 ≤ D.card := hUnionCard.trans (card_le_card hUnionSub)
  have hPure (y : Fin 67) (hyS : y ∈ S) : PureAt G y := by
    have hyH := hSsub hyS
    by_cases hy8 : spokes G H y = 8
    · intro l hyl
      by_cases hlH : l ∈ H
      · exact ((h.1 y hyH hy8).1 l hlH hyl).elim
      · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hy8 hlH hyl
    · exact three_marks_all_nine_seven_unmarked_pure ctx hH hAlpha h hm hRows hyH hy8
  refine ⟨hCard,?_⟩
  intro l hl y hy hAdj
  have hBare : Bare G l y := flipBare (hPure y hy l hAdj)
  have hPos : 0 < bareContacts G S l := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hBare⟩⟩
  have hZero := (mem_filter.mp hl).2
  omega

#print axioms three_marks_universal_fifteen_low_reservoir
end Erdos151.Order67.AfterIsolation
