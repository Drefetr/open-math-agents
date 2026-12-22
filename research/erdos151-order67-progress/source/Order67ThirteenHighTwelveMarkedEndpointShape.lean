import Order67ThirteenHighTwelveMarkedArithmetic
import Order67ThirteenHighTwelveLocalEndpointBudget

/-! Actual marked bare-row endpoints obey the two candidate shapes. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_marked_endpoint_shape
    {u : Fin 67} (e : Endpoint G H (bareRow G u))
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hm : e.marks.card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) :
    (e.marks.card = 4 ∧ e.J.card = 11 ∧ e.width = 5 ∧ e.markCount = 3 ∧ e.raw = 79 ∧ e.deficit = 4) ∨
    (4 ≤ e.marks.card ∧ e.J.card = 12 ∧ e.width = 7 ∧ e.markCount + 1 = e.marks.card ∧
      88 ≤ e.raw ∧ e.deficit + 4 ≤ e.marks.card) := by
  let U := e.marks
  let S := e.J ∩ H
  let L := e.J \ H
  have hPart := card_sdiff_add_card_inter e.J H
  change L.card + S.card = e.J.card at hPart
  have hHigh : (∑ x ∈ S, bareDegree G x) ≤ 9 * S.card + e.deficit := by
    have hh := sum_le_sum (s := S) (fun x hx => hGrade x (mem_inter.mp hx).2)
    simpa [sum_add_distrib,Endpoint.deficit,Nat.mul_comm] using hh
  have hLow : (∑ x ∈ L, bareDegree G x) ≤ 5 * L.card := by
    have hh := sum_le_sum (s := L) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    simpa [Nat.mul_comm] using hh
  have hRaw := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = e.raw at hRaw
  have hSoft : e.raw ≤ 5 * e.J.card + 4 * e.width + e.deficit := by
    change e.raw ≤ 5 * e.J.card + 4 * S.card + e.deficit
    omega
  have hHardEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 3 else 0) ≤ 12 := by
    by_cases hxU : x ∈ U
    · have hx8 : spokes G H x = 8 := (mem_filter.mp hxU).2
      have hh := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP (mem_inter.mp hx).2
      simp only [hxU,if_true]
      omega
    · have hh := (bare_degree_le_independence_number G x).trans hAlpha.le
      simpa [hxU] using hh
  have hSU : S.filter (fun x => x ∈ U) = e.J ∩ U := by
    ext x
    simp only [S,U,Endpoint.marks,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  have hIndicator : (∑ x ∈ S, (if x ∈ U then 3 else 0)) = e.markCount * 3 := by
    rw [← sum_filter,hSU,sum_const,smul_eq_mul]
    rfl
  have hHard := sum_le_sum hHardEach
  rw [sum_add_distrib,hIndicator,sum_const,smul_eq_mul] at hHard
  have hMax : e.raw + 3 * e.markCount ≤ 5 * e.J.card + 7 * e.width := by
    change (∑ x ∈ S, bareDegree G x) + e.markCount * 3 ≤ S.card * 12 at hHard
    change e.raw + 3 * e.markCount ≤ 5 * e.J.card + 7 * S.card
    omega
  have huM : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hOmit : 0 < (U \ e.J).card := card_pos.mpr ⟨u,mem_sdiff.mpr ⟨huM,huJ⟩⟩
  have hMarks := card_sdiff_add_card_inter U e.J
  rw [inter_comm] at hMarks
  change (U \ e.J).card + e.markCount = U.card at hMarks
  change (U \ e.J).card + e.markCount = e.marks.card at hMarks
  have hk : e.markCount + 1 ≤ e.marks.card := by omega
  obtain ⟨hSize,hWidth,hRet,hContacts⟩ := e.bare_row_bounds
  have hBounds : e.width + 17 ≤ 2 * e.J.card ∧ 17 ≤ e.retainedLow u + e.J.card ∧
      18 ≤ e.totalContacts u + e.J.card := by simp only [hu9,hu8] at hSize hWidth hRet hContacts; omega
  have hn : 9 ≤ e.J.card := by rw [hu9] at hSize; omega
  have hFloor := e.floor_cases hn hAlpha
  have hRawFloor := e.raw_root_floor ctx huH huJ
  have hFloorRaw : e.floor + 16 ≤ e.raw + e.J.card := by omega
  have hBudget := e.marked_budget ctx hH hAlpha hP huH huJ
  rw [if_pos hu8] at hBudget
  have hCross : e.floor + e.marks.card + 17 + e.deficit ≤
      6 * e.J.card + 27 + 2 * e.markCount := by omega
  exact MarkedArithmetic.marked_endpoints hm hk hFloor hBounds.1 hFloorRaw hSoft hMax hCross

#print axioms gen03_marked_endpoint_shape
end Erdos151.Order67.LocalEndpoint
