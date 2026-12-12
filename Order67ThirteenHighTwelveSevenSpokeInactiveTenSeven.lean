import Order67ThirteenHighTwelveSevenSpokeInactiveElevenSix
import Order67ThirteenHighTwelveSevenSpokeCrossing

/-! Endpoint and actual common-mark tools for inactive (10,7) roots. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow bare_row_cut)
open LocalEndpoint
open LocalEndpoint.Endpoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

/-- No independent eleven-set can retain seven bare low contacts to a
(10,7) root. -/
theorem seven_low_extension_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) {x : Fin 67}
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx7 : spokes G H x = 7)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hxI : x ∉ I) (hRet : 7 ≤ bareContacts G (I \ H) x) : False := by
  let e : Endpoint G H I := Classical.choice (LocalEndpoint.exists_endpoint (H := H) hI)
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hSize := e.size
  have hSteps : e.steps ≤ 1 := by rw [hSize] at hMax; rw [hI11] at hMax; omega
  have hFloorCases := e.floor_cases (by rw [hSize,hI11]; omega) hAlpha
  have hCases : (e.J.card = 11 ∧ e.floor = 74) ∨ (e.J.card = 12 ∧ e.floor = 84) := by
    rcases hFloorCases with h9 | h10 | h11 | h12
    · omega
    · omega
    · exact Or.inl h11
    · exact Or.inr h12
  let C0 := (I \ H).filter (Bare G x)
  have hC0 : 7 ≤ C0.card := by simpa [C0, bareContacts] using hRet
  have hC0sub : C0 ⊆ I := fun z hz => (mem_sdiff.mp (mem_filter.mp hz).1).1
  have hRetain := e.retains_contacts C0 hC0sub
  have hC0Jsub : C0 ∩ e.J ⊆ (e.J \ H).filter (Bare G x) := by
    intro z hz
    have hzC := (mem_inter.mp hz).1
    have hzJ := (mem_inter.mp hz).2
    have hzLow := (mem_sdiff.mp (mem_filter.mp hzC).1).2
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzJ,hzLow⟩,(mem_filter.mp hzC).2⟩
  have hRetLow : 7 - e.steps ≤ e.retainedLow x := by
    have hCount : (C0 ∩ e.J).card ≤ e.retainedLow x := by
      change (C0 ∩ e.J).card ≤ ((e.J \ H).filter (Bare G x)).card
      exact card_le_card hC0Jsub
    omega
  have hxJ : x ∉ e.J := by
    intro hx
    have hPos : 0 < (C0 ∩ e.J).card := by
      have hKeepCount : 6 ≤ (C0 ∩ e.J).card := by omega
      omega
    obtain ⟨z,hz⟩ := card_pos.mp hPos
    have hzC := (mem_inter.mp hz).1
    have hzJ := (mem_inter.mp hz).2
    have hxz : G.Adj x z := (mem_filter.mp hzC).2.1
    exact e.independent hx hzJ (by
      intro heq
      subst z
      exact G.irrefl hxz) hxz
  have hRootFloor := e.raw_root_floor ctx hxH hxJ
  let r := 7 - e.steps
  have hRaw := endpoint_raw_plus_marks_cap ctx hH hAlpha hP e
  have hRootBudget0 := e.marked_budget ctx hH hAlpha hP hxH hxJ
  have hBudget : e.floor + e.marks.card + r + e.deficit ≤
      5 * e.J.card + 27 + 2 * e.markCount := by
    have hBudget' : e.floor + e.marks.card + e.retainedLow x + e.deficit + e.lowExcess ≤
        5 * e.J.card + 26 + 2 * e.markCount := by simpa [hx7] using hRootBudget0
    have hLow : r ≤ e.retainedLow x := by dsimp [r]; exact hRetLow
    omega
  have hWidthLow : e.width + r ≤ e.J.card := by
    have hCard : (e.J \ H).card + e.width = e.J.card := by
      simpa [Endpoint.width, Nat.add_comm] using card_sdiff_add_card_inter e.J H
    have hRetLe : e.retainedLow x ≤ (e.J \ H).card := by
      change ((e.J \ H).filter (Bare G x)).card ≤ _
      exact card_le_card (filter_subset _ _)
    have hLow : r ≤ e.retainedLow x := by dsimp [r]; exact hRetLow
    omega
  have hRawLow : e.floor + r ≤ e.raw + 2 := by
    have hTotal : r ≤ e.totalContacts x := by
      have hPart := bareContacts_partition (G := G) (I := e.J) (H := H) x
      change e.retainedLow x + bareContacts G (e.J ∩ H) x = e.totalContacts x at hPart
      have hLow : r ≤ e.retainedLow x := by dsimp [r]; exact hRetLow
      omega
    omega
  let k := e.markCount
  let m := e.marks.card
  let s := e.width
  let W := e.raw
  let f := e.floor
  let d := e.deficit
  have hKle : k ≤ m := by dsimp [k,m]; exact card_le_card inter_subset_right
  have hEtaCap : W + k ≤ 5 * e.J.card + 5 * s + d := by
    dsimp [W,k,s,d]
    omega
  have hBudget' : f + m + r + d ≤ 5 * e.J.card + 27 + 2 * k := by
    dsimp [f,m,d,k]
    exact hBudget
  have hFloorN := e.floor_cases (by rw [hSize,hI11]; omega) hAlpha
  have hNine : (e.J.card = 11 ∧ f = 74) ∨ (e.J.card = 12 ∧ f = 84) := by
    dsimp [f]
    rcases hFloorN with h9 | h10 | h11 | h12
    · omega
    · omega
    · exact Or.inl h11
    · exact Or.inr h12
  have hs : s + r ≤ e.J.card := by dsimp [s]; exact hWidthLow
  have hr : 18 ≤ e.J.card + r := by dsimp [r]; rw [hSize,hI11]; omega
  have hRaw'' : f + r ≤ W + 2 := by dsimp [f,W]; exact hRawLow
  have hSeven := seven_low_endpoint hNine hr hs hKle hRaw'' hEtaCap hBudget'
  omega

end Erdos151.Order67.SevenSpokes
