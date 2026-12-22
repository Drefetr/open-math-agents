import Order67ThirteenHighTwelvePositiveHighWidth
import Order67ThirteenHighTwelveNoEightGradeElevenFinish
import Order67ThirteenHighTwelveThreeMarkMaximumWidth
import Order67ThirteenHighTwelveAtMostThreeMarks

/-! Every original grade-eleven vertex at independence twelve is pure and has at least one spoke per mark. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_grade_eleven_pure {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) {x : Fin 67} (hb : bareDegree G x = 11) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let m := (H.filter (fun z => spokes G H z = 8)).card
    1 ≤ m ∧ m ≤ 2 ∧ m ≤ spokes G H x ∧ spokes G H x ≤ 4 ∧ PureAt G x ∧ G.degree x = 11 := by
  intro H m
  have hx : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hg
    exact hv (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hm : 1 ≤ m := by
    by_contra! hh
    have hSp (z : Fin 67) (hz : z ∈ H) : spokes G H z ≤ 7 := by
      have hMax := ctx.spokesCap z hz
      by_contra! hg
      have h8 : spokes G H z = 8 := by omega
      have hp : 0 < m := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,h8⟩⟩
      omega
    have hTen := rank_twelve_no_eight_high_grade_le_ten ctx hH ha hSp hx
    omega
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hm
  have hP := RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hc hn ha
  have hm3 : m ≤ 3 := thirteen_high_rank_twelve_eight_spoke_count_le_three hG hc hn ha
  have hm2 : m ≤ 2 := by
    by_contra! hg
    have hTen := AfterIsolation.three_marks_high_grade_cap ctx hH ha hP h (show m = 3 by omega) x hx
    omega
  have hS := (AfterIsolation.original_positive_high_width_and_spokes hG hc hn ha hm).2 x hx
  change bareDegree G x + m ≤ 11 + spokes G H x at hS
  have hLim := (h.2 x hx).2 (by omega)
  change bareDegree G x + spokes G H x ≤ 15 at hLim
  have hPur := (AfterIsolation.grade_eleven_spokes_and_purity ctx hH ha h hx hb).2
  have hPure : PureAt G x := hPur (show 2 < 2*m+spokes G H x by omega)
  exact ⟨hm,hm2,by omega,by omega,hPure,(pure_vertex_degree_eq_bare_degree hPure).trans hb⟩

#print axioms rank_twelve_original_grade_eleven_pure
end Erdos151.Order67
