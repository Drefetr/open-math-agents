import Order67ThirteenHighTwelveThreeMarksSixSpokesLedger
import Order67ThirteenHighTwelveThreeMarksMaxNineEndpoint
import Order67ThirteenHighOrdinaryProbeFloors

/-! Terminal bounds on the original high set when unmarked highs have at most six spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem unmarked_six_spoke_budget (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (h : Conclusion G H) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hSix : ∀ z ∈ H, spokes G H z ≠ 8 → spokes G H z ≤ 6)
    (e : Endpoint G H I) {x : Fin 67} (hx : x ∈ H) (hout : x ∉ e.J) :
    e.raw + e.markCount ≤ 5*e.J.card + 4*e.width ∧
    e.width-e.markCount ≤ e.deficit ∧
    e.floor + 2*e.marks.card + e.retainedLow x + (e.width-e.markCount) + e.lowExcess ≤
      5*e.J.card + 26 + (if spokes G H x = 8 then 2 else 0) + 3*e.markCount := by
  have hIso (z : Fin 67) (hz : z ∈ H) (hc : spokes G H z = 8) : bareContacts G H z = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun j hj =>
      (h.1 z hz hc).1 j (mem_filter.mp hj).1 (mem_filter.mp hj).2.1))
  let S := e.J ∩ H
  have hMark : S.filter (fun j => spokes G H j = 8) = e.J ∩ e.marks := by
    ext j
    simp [S,Endpoint.marks,and_assoc]
  have hEach (j : Fin 67) (hj : j ∈ S) :
      1 ≤ (if spokes G H j = 8 then 1 else 0) + (7-spokes G H j) := by
    split
    · omega
    · rename_i hOff
      have := hSix j (mem_inter.mp hj).2 hOff
      omega
  have hD := sum_le_sum hEach
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← sum_filter,hMark,sum_const,smul_eq_mul,mul_one] at hD
  change e.width ≤ e.markCount + e.deficit at hD
  have hNo : ((e.J ∩ H).filter (fun z => bareDegree G z = 10)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h9 := hCap z (mem_inter.mp (mem_filter.mp hz).1).2
    have h10 := (mem_filter.mp hz).2
    omega
  have hRaw := (e.raw_with_grade_ten_count ctx (marked_grade h)
    (fun z hz => (hCap z hz).trans (by decide))
    (fun z hz => (hCap z hz).trans (Nat.le_add_right _ _))).1
  rw [hNo] at hRaw
  have hI := e.isolated_budget ctx hH hIso hx hout
  exact ⟨by omega,by omega,by omega⟩

theorem three_marks_six_spokes_mark_endpoint (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (ha : G.indepNum = 12) (h : Conclusion G H) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hSix : ∀ z ∈ H, spokes G H z ≠ 8 → spokes G H z ≤ 6)
    {x : Fin 67} (hx : x ∈ H) (h8 : spokes G H x = 8) (e : Endpoint G H (bareRow G x))
    (hm : e.marks.card = 3) :
    e.J.card = 11 ∧ e.width = 6 ∧ e.markCount = 2 ∧ e.retainedLow x = 5 ∧
    e.lowExcess = 0 ∧ e.raw = 77 := by
  have hb := marked_grade h x hx h8
  have hStart := (TwelveHighUpper.bare_row_card (G := G) x).trans hb
  obtain ⟨hout,_,_,hf,_⟩ := LocalEndpoint.ordinary_probe_floor ctx ha.le (by omega : 7 ≤ (bareRow G x).card)
    (fun _ hz => (mem_filter.mp hz).2.1) e
  obtain ⟨hRaw,_,hI⟩ := unmarked_six_spoke_budget ctx hH h hCap hSix e hx hout
  rw [hm,if_pos h8] at hI
  have hxM : x ∈ e.marks := mem_filter.mpr ⟨hx,h8⟩
  have hK := card_le_card (show e.J ∩ e.marks ⊆ e.marks.erase x from
    fun z hz => mem_erase.mpr ⟨fun he => hout (he ▸ (mem_inter.mp hz).1),(mem_inter.mp hz).2⟩)
  rw [card_erase_of_mem hxM,hm] at hK
  change e.markCount ≤ 3-1 at hK
  obtain ⟨hs,hw,hr,ht⟩ := e.bare_row_bounds
  have hFloor := e.raw_root_floor ctx hx hout
  exact six_spoke_mark_order hf (by omega) (by omega) (by omega) (by omega) hRaw (by omega)

theorem three_marks_six_spokes_nine_endpoint (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (ha : G.indepNum = 12) (h : Conclusion G H) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hSix : ∀ z ∈ H, spokes G H z ≠ 8 → spokes G H z ≤ 6)
    {x : Fin 67} (hx : x ∈ H) (h9 : bareDegree G x = 9) (h6 : spokes G H x = 6)
    (e : Endpoint G H (bareRow G x)) (hm : e.marks.card = 3) :
    (e.J.card = 10 ∧ e.width = 5 ∧ e.markCount = 1 ∧ e.lowExcess = 0 ∧ e.raw = 69) ∨
    (e.J.card = 11 ∧ e.width = 7 ∧ e.markCount = 3 ∧ e.lowExcess ≤ 1 ∧ 79+e.lowExcess ≤ e.raw) := by
  have hStart := (TwelveHighUpper.bare_row_card (G := G) x).trans h9
  obtain ⟨hout,_,_,hf,_⟩ := LocalEndpoint.ordinary_probe_floor ctx ha.le (by omega : 7 ≤ (bareRow G x).card)
    (fun _ hz => (mem_filter.mp hz).2.1) e
  obtain ⟨hRaw,_,hI⟩ := unmarked_six_spoke_budget ctx hH h hCap hSix e hx hout
  rw [hm,if_neg (show spokes G H x ≠ 8 by omega)] at hI
  have hK : e.markCount ≤ 3 := (card_le_card (inter_subset_right : e.J ∩ e.marks ⊆ e.marks)).trans_eq hm
  obtain ⟨hs,hw,hr,ht⟩ := e.bare_row_bounds
  have hFloor := e.raw_root_floor ctx hx hout
  exact six_spoke_nine_orders (retained := e.retainedLow x) hf hK (by omega) (by omega) (by omega) hRaw (by omega)

#print axioms unmarked_six_spoke_budget
#print axioms three_marks_six_spokes_mark_endpoint
#print axioms three_marks_six_spokes_nine_endpoint
end Erdos151.Order67.AfterIsolation
