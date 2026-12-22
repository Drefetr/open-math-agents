import Order67ThirteenHighTwelveMarkedNineAnchors

/-! Marked rows on the one- and two-mark grade-nine face force genuine (9,7) witnesses. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem few_marks_grade_nine_row_has_nine_seven {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    {x : Fin 67} (hxH : x ∈ H) (hx8 : spokes G H x = 8) (e : Endpoint G H (bareRow G x))
    (hm : e.marks.card ≤ 2) :
    let A := (e.J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
    e.J.card = 11 ∧ e.width = 6 ∧
      2*e.marks.card ≤ A.card + 3*e.markCount ∧
      1 ≤ A.card ∧ (e.marks.card = 1 → 2 ≤ A.card) := by
  intro A
  have hAnc := marked_row_grade_nine_anchors ctx hH ha hHigh h hCap hxH hx8 e
  rcases hAnc with ⟨hn,hw,hN⟩ | ⟨_,hM,_,_⟩
  case inr => omega
  have hRet := (marked_row_small_count_width ctx hH ha hHigh h hxH hx8 e hm).2.1
  have hxJ : x ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow x
    omega)
  have hIso (z : Fin 67) (hz : z ∈ H) (hc : spokes G H z = 8) : bareContacts G H z = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun v hv =>
      (h.1 z hz hc).1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1))
  have hBudget := e.isolated_budget ctx hH hIso hxH hxJ
  have hF : e.floor = 74 := by simp [Endpoint.floor,hn]
  rw [hF,if_pos hx8,hn] at hBudget
  have hPoint (z : Fin 67) (hz : z ∈ e.J ∩ H) :
      (if bareDegree G z = 9 then 1 else 0) ≤ (7-spokes G H z) +
        (if bareDegree G z = 9 ∧ spokes G H z = 7 then 1 else 0) := by
    have hs := ctx.spokesCap z (mem_inter.mp hz).2
    have hMark := marked_grade h z (mem_inter.mp hz).2
    split_ifs <;> omega
  have hSum := sum_le_sum hPoint
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hSum
  change ((e.J ∩ H).filter (fun z => bareDegree G z = 9)).card ≤ e.deficit + A.card at hSum
  have hM : x ∈ e.marks := mem_filter.mpr ⟨hxH,hx8⟩
  have hSub : e.J ∩ e.marks ⊆ e.marks.erase x := fun z hz =>
    mem_erase.mpr ⟨fun he => hxJ (he ▸ (mem_inter.mp hz).1),(mem_inter.mp hz).2⟩
  have hk := card_le_card hSub
  rw [card_erase_of_mem hM] at hk
  change e.markCount ≤ e.marks.card-1 at hk
  have hp := card_pos.mpr ⟨x,hM⟩
  exact ⟨hn,hw,by omega,by omega,fun _ => by omega⟩

#print axioms few_marks_grade_nine_row_has_nine_seven
end Erdos151.Order67.AfterIsolation
