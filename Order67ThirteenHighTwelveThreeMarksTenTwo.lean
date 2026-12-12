import Order67ThirteenHighTwelvePositiveRootFamily
import Order67ThirteenHighTwelvePositiveCover2C0U0
import Order67ThirteenHighTwelvePositiveCover2C0U1

namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open scoped Classical
set_option maxHeartbeats 1200000

theorem marked_core_2_all_rejected (k : Fin (positiveCoreWords 2).size) (u : Fin 2) {rows : List Nat}
    (hIso : ∀ j : Fin 2, (packedMask (row (positiveCoreWords 2) k) u.val).testBit j.val = false)
    (h : PositiveRootRows 2 (row (positiveCoreWords 2) k) u rows) :
    ∃ trace, positiveTraceRejected (packedCutRows 2 (row (positiveCoreWords 2) k) (packMasks rows))
      (7 <<< 2) u trace = true := by
  change Fin 2 at k
  fin_cases k <;> fin_cases u
  · exact marked_2_0_0_covered h
  · exact marked_2_0_1_covered h
  · exact ((by decide : (packedMask 34 0).testBit 1 ≠ false) (hIso 1)).elim
  · exact ((by decide : (packedMask 34 1).testBit 0 ≠ false) (hIso 0)).elim

theorem three_marks_no_grade_ten_two_spokes {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHi : ∀ z ∈ H, 6 ≤ bareDegree G z) (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (h : AfterIsolation.Conclusion G H) (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    {x : Fin 67} (hx : x ∈ H) (hb : bareDegree G x = 10) (hc : spokes G H x = 2) : False := by
  obtain ⟨q,k,u,rows,he,_,_,hIso,hRows,hSurvive⟩ :=
    three_mark_grade_ten_requires_trace_survivor ctx hH ha hHi hP h hm hx hb
  have hq : q = 2 := he.trans hc
  clear he
  subst q
  obtain ⟨trace,hReject⟩ := marked_core_2_all_rejected k u hIso hRows
  rw [hSurvive trace] at hReject
  contradiction

#print axioms marked_core_2_all_rejected
#print axioms three_marks_no_grade_ten_two_spokes
end Erdos151.Order67.RankTwelveSupport
