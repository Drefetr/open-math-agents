import Order67ThirteenHighTwelveMarkedNineAnchors
import Order67ThirteenHighTwelveAfterIsolationVerified
import Order67ThirteenHighTwelveAllNineWeighted

/-! An original rank-twelve counterexample of maximum grade at most nine has multiple grade-nine highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_grade_nine_population {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let M := H.filter (fun z => spokes G H z = 8)
    let A := H.filter (fun z => bareDegree G z = 9)
    (∀ z ∈ H, bareDegree G z ≤ 9) → 1 ≤ M.card ∧ 2 ≤ A.card ∧ (M.card ≤ 2 → 4 ≤ A.card) := by
  intro H M A hCap
  have hH : H.card = 13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hg
    exact hz (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hm : 1 ≤ M.card := by
    by_contra! he
    have h7 (z : Fin 67) (hz : z ∈ H) : spokes G H z ≤ 7 := by
      have hs := ctx.spokesCap z hz
      by_contra! h8
      have hzM : z ∈ M := mem_filter.mpr ⟨hz,by omega⟩
      exact (Nat.not_lt_of_ge (card_pos.mpr ⟨z,hzM⟩)) he
    obtain ⟨⟨x,hx,ht⟩,_⟩ := rank_twelve_no_eight_weighted_grade_ten_no_nine_seven hG hc hn ha h7
    have hh := hCap x hx
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hm
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hm
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) x)
  have hAll := AfterIsolation.marked_row_grade_nine_anchors ctx hH ha
    (fun z hz => (by decide : 5 ≤ 6).trans (mem_filter.mp hz).2) h hCap (mem_filter.mp hx).1 (mem_filter.mp hx).2 e
  have hSub : ((e.J ∩ H).filter (fun v => bareDegree G v = 9)).card ≤ A.card :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  refine ⟨hm,?_⟩
  rcases hAll with ⟨_,_,hh⟩ | ⟨_,hmm,_,hh⟩
  · exact ⟨(by decide : 2 ≤ 4).trans (hh.trans hSub),fun _ => hh.trans hSub⟩
  · change 3 ≤ M.card at hmm
    exact ⟨hh.trans hSub,fun hm2 => (by omega : False).elim⟩

theorem rank_twelve_original_maximum_grade_at_least_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) : ∃ z : Fin 67, 9 ≤ bareDegree G z := by
  by_contra! hCap
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let A := H.filter (fun z => bareDegree G z = 9)
  have hh : 2 ≤ A.card := (rank_twelve_original_grade_nine_population hG hc hn ha (fun z _ => (hCap z).le)).2.1
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.card by omega)
  exact (Nat.ne_of_lt (hCap z)) (mem_filter.mp hz).2

#print axioms rank_twelve_original_grade_nine_population
#print axioms rank_twelve_original_maximum_grade_at_least_nine
end Erdos151.Order67
