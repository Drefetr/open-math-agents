import Order67ThirteenHighTwelveRegularRootFourRowGivenSupport
import Order67ThirteenHighTwelveOneRealizedRowSixteen
import Order67ThirteenHighTwelveThreeMarksUniversalFifteenLowReservoir

/-! Every regular root has an actual endpoint with sixteen common low nonneighbors. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem regular_root_sixteen_low_endpoint
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) :
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ e.J.card = 12 ∧
      e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
      (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧
      16 ≤ ((lows H).filter fun l => bareContacts G (e.J ∩ H) l = 0).card ∧
      ∀ l ∈ (lows H).filter (fun l => bareContacts G (e.J ∩ H) l = 0),
        ∀ y ∈ e.J ∩ H, ¬ G.Adj y l := by
  obtain ⟨e,hxJ,hn,hw,hk,hr,_,_,_,hCharge⟩ :=
    three_marks_all_nine_seven_regular_root_incidence ctx hH hAlpha h hm hRows hxH hx8
  let S := e.J ∩ H
  let D := (lows H).filter fun l => bareContacts G S l = 0
  have hSsub : S ⊆ H := inter_subset_right
  have hScard : S.card = 8 := hw
  have hEm : e.marks.card = 3 := hm
  have hAllMarks : e.marks ⊆ e.J := by
    have hh := card_sdiff_add_card_inter e.marks e.J
    rw [inter_comm] at hh
    change (e.marks \ e.J).card + e.markCount = e.marks.card at hh
    have hz : (e.marks \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  have hMarks : H.filter (fun z => spokes G H z = 8) ⊆ S := by
    intro z hz
    exact mem_inter.mpr ⟨hAllMarks hz,(mem_filter.mp hz).1⟩
  have hxR : x ∈ H \ S := by
    refine mem_sdiff.mpr ⟨hxH,?_⟩
    intro hxS
    exact hxJ (mem_inter.mp hxS).1
  have hRow := (regular_root_four_row_given_support ctx hH hAlpha hP h hm hRows e hn hw hk hr hCharge).1
  have hPrivate : ∀ y ∈ (H \ S).erase x, 3 ≤ (highBarePrivateFiber G H y).card := by
    intro y hy
    have hyR := (mem_erase.mp hy).2
    have hyH := (mem_sdiff.mp hyR).1
    have hyS := (mem_sdiff.mp hyR).2
    have hy8 : spokes G H y ≠ 8 := fun hh => hyS (hMarks (mem_filter.mpr ⟨hyH,hh⟩))
    exact regular_root_three_private_lows ctx hH hAlpha h hm hRows hyH hy8
  have h16 : 16 ≤ D.card := one_realized_row_sixteen H S D x hH hSsub hScard rfl hxR hRow hPrivate
  have hOrd := (three_marks_universal_fifteen_low_reservoir ctx hH hAlpha hP h hm hRows S hSsub hScard hMarks).2
  exact ⟨e,hxJ,hn,hw,hk,hr,hCharge,h16,hOrd⟩

#print axioms regular_root_sixteen_low_endpoint
end Erdos151.Order67.AfterIsolation
