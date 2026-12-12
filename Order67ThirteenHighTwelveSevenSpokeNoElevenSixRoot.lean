import Order67ThirteenHighTwelveSevenSpokeInactiveNeighbor
import Order67ThirteenHighTwelveSevenSpokeInactiveElevenSix
import Order67ThirteenHighTwelveSevenSpokeArithmetic

/-! No grade-eleven, six-spoke high survives the at-most-five-mark case. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow bare_row_cut)
open LocalEndpoint
open LocalEndpoint.Endpoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem no_eleven_six_root
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hMarks5 : (H.filter (fun z => spokes G H z = 8)).card ≤ 5)
    {u : Fin 67} (huH : u ∈ H) (hu11 : bareDegree G u = 11)
    (hu6 : spokes G H u = 6) : False := by
  let I := bareRow G u
  have hI : G.IsIndepSet I := TwelveHighUpper.bare_row_independent u
  have hIcard : I.card = 11 := (TwelveHighUpper.bare_row_card (G := G) u).trans hu11
  let e : Endpoint G H I := Classical.choice (LocalEndpoint.exists_endpoint (H := H) hI)
  have hSize := e.size
  have hMax : e.J.card ≤ 12 := e.independent.card_le_indepNum.trans_eq hAlpha
  have hSteps : e.steps ≤ 1 := by rw [hSize,hIcard] at hMax; omega
  have hNlo : 11 ≤ e.J.card := by rw [hSize,hIcard]; omega
  have hFloorCases := e.floor_cases (by omega : 9 ≤ e.J.card) hAlpha
  have hCases : (e.J.card = 11 ∧ e.floor = 74) ∨ (e.J.card = 12 ∧ e.floor = 84) := by
    rcases hFloorCases with h9 | h10 | h11 | h12
    · omega
    · omega
    · exact Or.inl h11
    · exact Or.inr h12
  have hBounds := e.bare_row_bounds
  have hWidth : e.width + 17 ≤ 2 * e.J.card := by
    rcases hBounds with ⟨_, hwidth, _, _⟩
    omega
  have huNotJ : u ∉ e.J := by
    intro huJ
    have hRet := e.retains_contacts I Subset.rfl
    have hIempty : (I ∩ e.J).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzI,hzJ⟩ := mem_inter.mp hz
      have huz : G.Adj u z := (mem_filter.mp hzI).2.1
      exact e.independent huJ hzJ (by intro heq; subst z; exact G.irrefl huz) huz
    rw [hIcard,hIempty] at hRet
    omega
  have hRootFloor := e.raw_root_floor ctx huH huNotJ
  have hContactLower : 11 ≤ e.totalContacts u + e.steps := by
    rcases hBounds with ⟨_,_,_,htotal⟩
    omega
  have hRaw : e.floor + 20 ≤ e.raw + e.J.card := by
    rw [hSize,hIcard]
    have hq : 20 ≤ e.totalContacts u - 2 + (11 + e.steps) := by omega
    omega
  have hBudget := e.marked_budget ctx hH hAlpha hP huH huNotJ
  have hRootBudget : e.floor + e.marks.card + 17 + e.deficit + e.lowExcess ≤
      6 * e.J.card + 26 + 2 * e.markCount := by
    have hBudget' : e.floor + e.marks.card + e.retainedLow u + e.deficit + e.lowExcess ≤
        5 * e.J.card + 26 + 2 * e.markCount := by simpa [hu6] using hBudget
    have hRet' : 17 ≤ e.J.card + e.retainedLow u := by
      rw [hSize,hIcard]
      rcases hBounds with ⟨_,_,hlow,_⟩
      omega
    omega
  have hRawCap := endpoint_raw_plus_marks_cap ctx hH hAlpha hP e
  let eta := 5 * e.J.card + 5 * e.width + e.deficit - (e.raw + e.markCount)
  have hCap : e.raw + e.markCount + eta =
      5 * e.J.card + 5 * e.width + e.deficit := by
    dsimp [eta]
    omega
  have hKle : e.markCount ≤ e.marks.card := card_le_card inter_subset_right
  have hShape := eleven_six_shape hCases hWidth hKle hRaw hCap hRootBudget
  rcases hShape with ⟨hn12,hs7,hkm,hDelta,hEta,hLam⟩
  have hFull : e.markCount = e.marks.card := by omega
  have hExact : e.raw + e.markCount =
      5 * e.J.card + 5 * e.width + e.deficit := by rw [hEta] at hCap; omega
  have hZero := endpoint_exact_deficit_zero ctx hH hAlpha hP e hFull hExact
  have hm3 : e.marks.card = 3 := by rw [hZero] at hDelta; omega
  have hk3 : e.markCount = 3 := by omega
  have hMarksSub : e.marks ⊆ e.J := by
    have hc := card_sdiff_add_card_inter e.marks e.J
    rw [inter_comm] at hc
    change (e.marks \ e.J).card + e.markCount = e.marks.card at hc
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  have hS : (e.J ∩ H).card = 7 := by simpa [Endpoint.width] using hs7
  have hM : (e.J ∩ e.marks).card = 3 := by simpa [Endpoint.markCount] using hk3
  let V := (e.J ∩ H) \ (e.J ∩ e.marks)
  have hVcard : V.card = 4 := by
    have hc := card_sdiff_add_card_inter (e.J ∩ H) (e.J ∩ e.marks)
    have hSub : e.J ∩ e.marks ⊆ e.J ∩ H := by
      intro z hz
      exact mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_filter.mp (mem_inter.mp hz).2).1⟩
    have hInter : (e.J ∩ H) ∩ (e.J ∩ e.marks) = e.J ∩ e.marks := inter_eq_right.mpr hSub
    rw [hInter,hS,hM] at hc
    exact Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using hc)
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [hVcard]; decide : 0 < V.card)
  have hvJH := (mem_sdiff.mp hv).1
  have hvNotM := (mem_sdiff.mp hv).2
  have hvJ := (mem_inter.mp hvJH).1
  have hvH := (mem_inter.mp hvJH).2
  have hvNotMark : v ∉ e.marks := by
    intro hvM
    exact hvNotM (mem_inter.mpr ⟨hvJ,hvM⟩)
  have hSat := endpoint_cap_saturation ctx hH hAlpha hP e hExact
  have hv7 : spokes G H v = 7 := by
    have hTerm : 7 - spokes G H v ≤ e.deficit := by
      dsimp [Endpoint.deficit]
      exact single_le_sum (s := e.J ∩ H) (f := fun z => 7 - spokes G H z)
        (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hvH⟩)
    have hv8 : spokes G H v ≠ 8 := by
      intro hc
      exact hvNotMark (mem_filter.mpr ⟨hvH,hc⟩)
    have hSp := ctx.spokesCap v hvH
    have hAt := hSat v (mem_inter.mpr ⟨hvJ,hvH⟩)
    omega
  have hv10 : bareDegree G v = 10 := by
    have hAt := hSat v (mem_inter.mpr ⟨hvJ,hvH⟩)
    simp [hv7] at hAt
    omega
  have hvInactive : InactiveMark G H v := by
    intro y hyMark hvBare
    have hyM : y ∈ e.marks := by simpa [Endpoint.marks] using hyMark
    have hyJ := hMarksSub hyM
    exact e.independent hvJ hyJ (by intro heq; subst y; exact G.irrefl hvBare.1) hvBare.1
  exact no_inactive_ten_seven_root ctx hH hAlpha hP hMarks5 hvH hv10 hv7 hvInactive

#print axioms no_eleven_six_root
end Erdos151.Order67.SevenSpokes
