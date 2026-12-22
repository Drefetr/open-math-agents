import Order67ThirteenHighTwelveGradeElevenSpokeGap
import Order67ThirteenHighTwelveElevenThreeCoreM2C2176U0
import Order67ThirteenHighTwelveElevenThreeCoreM1C2176U0
import Order67ThirteenHighTwelveElevenThreeLightM2C0U0
import Order67ThirteenHighTwelveElevenThreeLightM2C0U1
import Order67ThirteenHighTwelveElevenThreeLightM2C0U2
import Order67ThirteenHighTwelveElevenThreeLightM1C0U0
import Order67ThirteenHighTwelveElevenThreeLightM1C0U1
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2

/-! Three-vertex omitted cores force at least two more low spokes than marks. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open scoped Classical

private theorem eleven_three_core_rejected {q : Nat} (hq : 1 ≤ q) (hq2 : q ≤ 2)
    (k : Fin (positiveCoreWords 3).size) (u : Fin 3) {rows : List Nat}
    (hIso : ∀ j : Fin 3, (packedMask (row (positiveCoreWords 3) k) u.val).testBit j.val = false)
    (h : MarkedRootRows q 3 (row (positiveCoreWords 3) k) u rows) :
    ∃ tr, gradeElevenTraceRejected (packedCutRows 3 (row (positiveCoreWords 3) k) (packMasks rows))
      ((2^q-1) <<< 3) u tr = true := by
  change Fin 3 at k
  fin_cases k <;> fin_cases u
  · interval_cases q
    · exact light_eleven_three_m1_c0_u0_covered h
    · exact light_eleven_three_m2_c0_u0_covered h
  · interval_cases q
    · exact light_eleven_three_m1_c0_u1_covered h
    · exact light_eleven_three_m2_c0_u1_covered h
  · interval_cases q
    · exact light_eleven_three_m1_c0_u2_covered h
    · exact light_eleven_three_m2_c0_u2_covered h
  · interval_cases q
    · exact eleven_three_m1_c2176_u0_covered h
    · exact eleven_three_m2_c2176_u0_covered h
  · exact ((by decide : (packedMask 2176 1).testBit 2 ≠ false) (hIso 2)).elim
  · exact ((by decide : (packedMask 2176 2).testBit 1 ≠ false) (hIso 1)).elim
  · exact ((by decide : (packedMask 3204 0).testBit 2 ≠ false) (hIso 2)).elim
  · exact ((by decide : (packedMask 3204 1).testBit 2 ≠ false) (hIso 2)).elim
  · exact ((by decide : (packedMask 3204 2).testBit 0 ≠ false) (hIso 0)).elim

theorem rank_twelve_original_grade_eleven_two_spoke_gap {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) {x : Fin 67} (hb : bareDegree G x = 11) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let m := (H.filter (fun z => spokes G H z = 8)).card
    1 ≤ m ∧ m ≤ 2 ∧ m+2 ≤ spokes G H x ∧ spokes G H x ≤ 4 ∧ PureAt G x ∧ G.degree x = 11 := by
  intro H m
  obtain ⟨hm,hm2,hle,h4,hPure,hDeg⟩ := rank_twelve_original_grade_eleven_spoke_gap hG hc hn ha hb
  change 1 ≤ m at hm
  change m ≤ 2 at hm2
  change m < spokes G H x at hle
  refine ⟨hm,hm2,?_,h4,hPure,hDeg⟩
  by_contra! hle'
  have he : m+1 = spokes G H x := by omega
  have hH : H.card = 13 := hc
  have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hm
  obtain ⟨r,k,u,rows,hr,_,_,hIso,hRows,hSurv⟩ := few_marks_grade_eleven_requires_trace_survivor
    ctx hH ha (fun _ hz => (mem_filter.mp hz).2) hm hm2 h rfl hxH hb
  have hThree : r = 3 := by omega
  subst r
  obtain ⟨tr,ht⟩ := eleven_three_core_rejected hm hm2 k u hIso hRows
  rw [hSurv tr] at ht
  contradiction

#print axioms rank_twelve_original_grade_eleven_two_spoke_gap
end Erdos151.Order67.RankTwelveSupport
