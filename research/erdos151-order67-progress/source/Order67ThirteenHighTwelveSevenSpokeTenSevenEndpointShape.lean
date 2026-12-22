import Order67ThirteenHighTwelveSevenSpokeCapSaturation
import Order67ThirteenHighTwelveSevenSpokeArithmetic

/-! Actual endpoint shape for a grade-ten, seven-spoke bare row. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow bare_row_cut)
open LocalEndpoint
open LocalEndpoint.Endpoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem exists_ten_seven_endpoint_profile
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) {x : Fin 67}
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx7 : spokes G H x = 7) :
    ∃ e : Endpoint G H (bareRow G x),
      e.J.card = 12 ∧ e.width = 7 ∧ 90 ≤ e.raw ∧
        e.marks.card + 3 + e.deficit + e.lowExcess ≤ 2 * e.markCount := by
  let I := bareRow G x
  have hI : G.IsIndepSet I := TwelveHighUpper.bare_row_independent x
  let e : Endpoint G H I := Classical.choice (LocalEndpoint.exists_endpoint (H := H) hI)
  have hSize := e.size
  have hIcard : I.card = 10 := (TwelveHighUpper.bare_row_card (G := G) x).trans hx10
  have hMax : e.J.card ≤ 12 := e.independent.card_le_indepNum.trans_eq hAlpha
  have hSteps : e.steps ≤ 2 := by rw [hSize,hIcard] at hMax; omega
  have hxJ : x ∉ e.J := by
    intro hxSel
    have hRowHigh : (I ∩ H).card = 3 := by
      have hc := (bare_row_cut (G := G) (H := H) x).1
      change (I ∩ H).card + spokes G H x = bareDegree G x at hc
      omega
    have hKeep := e.retains_contacts (I ∩ H) (inter_subset_left)
    have hPos : 0 < ((I ∩ H) ∩ e.J).card := by omega
    obtain ⟨z,hz⟩ := card_pos.mp hPos
    have hzIH := (mem_inter.mp hz).1
    have hzJ := (mem_inter.mp hz).2
    have hzRow := (mem_inter.mp hzIH).1
    have hzx : Bare G x z := (mem_filter.mp hzRow).2
    exact e.independent hxSel hzJ (by intro heq; subst z; exact G.irrefl hzx.1) hzx.1
  have hBounds := e.bare_row_bounds
  have hnLo : 10 ≤ e.J.card := by rw [hSize,hIcard]; omega
  have hFloorCases := e.floor_cases (by omega : 9 ≤ e.J.card) hAlpha
  have hCases : (e.J.card = 10 ∧ e.floor = 63) ∨
      (e.J.card = 11 ∧ e.floor = 74) ∨ (e.J.card = 12 ∧ e.floor = 84) := by
    rcases hFloorCases with h9 | h10 | h11 | h12
    · omega
    · exact Or.inl h10
    · exact Or.inr (Or.inl h11)
    · exact Or.inr (Or.inr h12)
  let n := e.J.card
  let s := e.width
  let W := e.raw
  let f := e.floor
  let k := e.markCount
  let m := e.marks.card
  let d := e.deficit
  let eta := 5 * e.J.card + 5 * e.width + e.deficit - (e.raw + e.markCount)
  let lam := e.lowExcess
  have hWidth : s + 17 ≤ 2 * n := by
    rcases hBounds with ⟨_, hwidth, _, _⟩
    dsimp [s,n]
    rw [hx7] at hwidth
    have hs := hSize
    rw [hIcard] at hs
    omega
  have hnsteps : n = 10 + e.steps := by
    dsimp [n]
    rw [hSize,hIcard]
  have hTot : 18 ≤ n + e.totalContacts x - 2 := by
    rcases hBounds with ⟨_, _, _, htotal⟩
    rw [hx10] at htotal
    omega
  have hRawFloor := e.raw_root_floor ctx hxH hxJ
  have hRaw : f + 18 ≤ W + n := by
    dsimp [f,W,n]
    omega
  have hRawCap := endpoint_raw_plus_marks_cap ctx hH hAlpha hP e
  have hCap : W + k + eta = 5 * n + 5 * s + d := by
    dsimp [W,k,eta,n,s,d]
    omega
  have hKle : k ≤ m := by dsimp [k,m]; exact card_le_card inter_subset_right
  have hRetLow : 17 ≤ n + e.retainedLow x := by
    rcases hBounds with ⟨_, _, hlow, _⟩
    dsimp [n]
    rw [hx7] at hlow
    rw [hSize,hIcard]
    omega
  have hBudget0 := e.marked_budget ctx hH hAlpha hP hxH hxJ
  have hBudget : f + m + 17 + d + lam ≤ 6 * n + 26 + 2 * k := by
    dsimp [f,m,d,lam,n,k]
    simp [hx7] at hBudget0
    omega
  have hExactZero : k = m → eta = 0 → d = 0 := by
    intro hkm heta
    have hFull : e.markCount = e.marks.card := by dsimp [k,m] at hkm; omega
    have hzero := ten_seven_delta_zero_of_full_marks ctx hH hAlpha hP e hFull heta hCap
    dsimp [d]
    exact hzero
  have hN : (n = 10 ∧ f = 63) ∨ (n = 11 ∧ f = 74) ∨ (n = 12 ∧ f = 84) := by
    dsimp [n,f]
    exact hCases
  have hShape := ten_seven_shape hN hWidth hKle hRaw hCap hBudget hExactZero
  rcases hShape with ⟨hn12,hs7,hW90,hProfile⟩
  refine ⟨e,?_,?_,hW90,?_⟩
  · simpa [n] using hn12
  · simpa [s] using hs7
  · simpa [m,k,d,lam] using hProfile

#print axioms exists_ten_seven_endpoint_profile
end Erdos151.Order67.SevenSpokes
