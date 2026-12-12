import Order67ThirteenHighTwelveTenRegularRootsFourSupports
import Order67ThirteenHighTwelveRegularFourSupports
import Order67ThirteenHighTwelveRegularRootFourRowGivenSupport
import Order67ThirteenHighTwelveThreeRealizedRowsSeventeen
import Order67ThirteenHighTwelveThreeMarksUniversalFifteenLowReservoir

/-! Four high supports force an actual common support with at least seventeen low nonneighbors. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem three_marks_four_supports_seventeen_low
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (family : Fin 4 → Finset (Fin 67))
    (hCover : ∀ S : Finset (Fin 67), S ⊆ H → G.IsIndepSet S → S.card = 8 →
      H.filter (fun z => spokes G H z = 8) ⊆ S → ∃ k, S = family k) :
    ∃ S : Finset (Fin 67), (∃ k, S = family k) ∧
      ∃ X : Finset (Fin 67), X ⊆ H \ S ∧ X.card = 3 ∧
      (∀ x ∈ X, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧
        e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S) ∧
      17 ≤ ((lows H).filter fun l => bareContacts G S l = 0).card ∧
      ∀ l ∈ (lows H).filter (fun l => bareContacts G S l = 0), ∀ y ∈ S, ¬ G.Adj y l := by
  obtain ⟨S,hFamily,X,hXsub,hXcard,hRoot⟩ :=
    ten_regular_roots_three_shared_support ctx hH hAlpha h hm hRows family hCover
  have hXne : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨x0,hx0⟩ := hXne
  obtain ⟨e0,_,hn0,hw0,hk0,hr0,hc0,heq0⟩ := hRoot x0 hx0
  have hSsub : S ⊆ H := by rw [← heq0]; exact inter_subset_right
  have hScard : S.card = 8 := by rw [← heq0]; exact hw0
  have hEm : e0.marks.card = 3 := hm
  have hAllMarks : e0.marks ⊆ e0.J := by
    have hh := card_sdiff_add_card_inter e0.marks e0.J
    rw [inter_comm] at hh
    change (e0.marks \ e0.J).card + e0.markCount = e0.marks.card at hh
    have hz : (e0.marks \ e0.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  have hMarks : H.filter (fun z => spokes G H z = 8) ⊆ S := by
    intro z hz
    rw [← heq0]
    exact mem_inter.mpr ⟨hAllMarks hz,(mem_filter.mp hz).1⟩
  let D := (lows H).filter fun l => bareContacts G S l = 0
  have hRowsD (x : Fin 67) (hx : x ∈ X) : (D.filter (Bare G x)).card = 4 ∧
      (∑ y ∈ (H \ S).erase x, bareContacts G (D.filter (Bare G x)) y) ≤ 1 := by
    obtain ⟨e,_,hn,hw,hk,hr,hCharge,heq⟩ := hRoot x hx
    have hh := regular_root_four_row_given_support ctx hH hAlpha hP h hm hRows e hn hw hk hr hCharge
    simpa only [heq] using hh
  have hPrivate : ∀ y ∈ (H \ S) \ X, 3 ≤ (highBarePrivateFiber G H y).card := by
    intro y hy
    have hyR := (mem_sdiff.mp hy).1
    have hyH := (mem_sdiff.mp hyR).1
    have hyS := (mem_sdiff.mp hyR).2
    have hy8 : spokes G H y ≠ 8 := fun hh => hyS (hMarks (mem_filter.mpr ⟨hyH,hh⟩))
    exact regular_root_three_private_lows ctx hH hAlpha h hm hRows hyH hy8
  have h17 : 17 ≤ D.card := three_realized_rows_seventeen H S D X hH hSsub hScard rfl hXsub hXcard
    (fun x hx => (hRowsD x hx).1) (fun x hx => (hRowsD x hx).2) hPrivate
  have hOrd := (three_marks_universal_fifteen_low_reservoir ctx hH hAlpha hP h hm hRows S hSsub hScard hMarks).2
  exact ⟨S,hFamily,X,hXsub,hXcard,hRoot,h17,hOrd⟩

#print axioms three_marks_four_supports_seventeen_low

theorem three_marks_regular_seventeen_low
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ S X : Finset (Fin 67), X ⊆ H \ S ∧ X.card = 3 ∧
      (∀ x ∈ X, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧
        e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S) ∧
      17 ≤ ((lows H).filter fun l => bareContacts G S l = 0).card ∧
      ∀ l ∈ (lows H).filter (fun l => bareContacts G S l = 0), ∀ y ∈ S, ¬ G.Adj y l := by
  obtain ⟨family,hCover⟩ := three_marks_regular_four_supports ctx hH hAlpha h hm hRows
  obtain ⟨S,_,X,hXsub,hXcard,hRoot,h17,hOrd⟩ :=
    three_marks_four_supports_seventeen_low ctx hH hAlpha hP h hm hRows family hCover
  exact ⟨S,X,hXsub,hXcard,hRoot,h17,hOrd⟩

#print axioms three_marks_regular_seventeen_low

end Erdos151.Order67.AfterIsolation
