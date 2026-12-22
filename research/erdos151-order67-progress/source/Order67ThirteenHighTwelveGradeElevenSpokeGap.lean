import Order67ThirteenHighTwelveGradeElevenRootFamily
import Order67ThirteenHighTwelveGradeElevenPure
import Order67ThirteenHighTwelveElevenFewReplayM1R2U0
import Order67ThirteenHighTwelveElevenFewReplayM1R2U1
import Order67ThirteenHighTwelveElevenFewReplayM2R2U0
import Order67ThirteenHighTwelveElevenFewReplayM2R2U1

/-! A grade-eleven high has strictly more low spokes than there are eight-spoke marks. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open scoped Classical

private theorem eleven_two_core_rejected {q : Nat} (hq : 1 ≤ q) (hq2 : q ≤ 2)
    (k : Fin (positiveCoreWords 2).size) (u : Fin 2) {rows : List Nat}
    (hIso : ∀ j : Fin 2, (packedMask (row (positiveCoreWords 2) k) u.val).testBit j.val = false)
    (h : MarkedRootRows q 2 (row (positiveCoreWords 2) k) u rows) :
    ∃ tr, gradeElevenTraceRejected (packedCutRows 2 (row (positiveCoreWords 2) k) (packMasks rows))
      ((2^q-1) <<< 2) u tr = true := by
  change Fin 2 at k
  fin_cases k <;> fin_cases u
  · interval_cases q
    · exact eleven_few_m1_r2_u0 h
    · exact eleven_few_m2_r2_u0 h
  · interval_cases q
    · exact eleven_few_m1_r2_u1 h
    · exact eleven_few_m2_r2_u1 h
  · exact ((by decide : (packedMask 34 0).testBit 1 ≠ false) (hIso 1)).elim
  · exact ((by decide : (packedMask 34 1).testBit 0 ≠ false) (hIso 0)).elim

theorem rank_twelve_original_grade_eleven_spoke_gap {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) {x : Fin 67} (hb : bareDegree G x = 11) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let m := (H.filter (fun z => spokes G H z = 8)).card
    1 ≤ m ∧ m ≤ 2 ∧ m < spokes G H x ∧ spokes G H x ≤ 4 ∧ PureAt G x ∧ G.degree x = 11 := by
  intro H m
  obtain ⟨hm,hm2,hle,h4,hPure,hDeg⟩ := rank_twelve_original_grade_eleven_pure hG hc hn ha hb
  change 1 ≤ m at hm
  change m ≤ 2 at hm2
  change m ≤ spokes G H x at hle
  refine ⟨hm,hm2,?_,h4,hPure,hDeg⟩
  by_contra! hle'
  have he : m = spokes G H x := Nat.le_antisymm hle hle'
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
  have hTwo : r = 2 := by omega
  subst r
  obtain ⟨tr,ht⟩ := eleven_two_core_rejected hm hm2 k u hIso hRows
  rw [hSurv tr] at ht
  contradiction

#print axioms rank_twelve_original_grade_eleven_spoke_gap
end Erdos151.Order67.RankTwelveSupport
