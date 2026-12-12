import Order67ThirteenHighTwelveThreeMarksMaxNinePure
import Order67ThirteenHighTwelveThreeMarksMixedPrivateLows

/-! Original-graph consequences of a (9,7) root on mixed three-mark profiles. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem rank_twelve_original_mixed_nine_seven_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun z => spokes G H z = 8)).card = 3 → (∀ z ∈ H, bareDegree G z ≤ 9) →
    ∀ x ∈ H, bareDegree G x = 9 → spokes G H x = 7 →
      PureAt G x ∧
      (∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ bareRow G x ∩ H ⊆ e.J ∧
        e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        e.deficit + e.lowExcess ≤ 1 ∧ e.raw ≤ 89) ∧
      ((∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z = 2) →
        3 ≤ (AfterIsolation.highBarePrivateFiber G H x).card) := by
  intro H hm hCap x hx h9 h7
  have hH : H.card = 13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hIsol := AfterIsolation.original_graph_after_isolation hG hc hn ha
    (show 1 ≤ (H.filter (fun z => spokes G H z = 8)).card by omega)
  exact ⟨AfterIsolation.three_marks_max_nine_nine_seven_pure ctx hH ha hIsol hm hCap hx h9 h7,
    AfterIsolation.three_marks_max_nine_nine_seven_endpoint ctx hH ha hIsol hm hCap hx h9 h7,
    fun hTwo => AfterIsolation.mixed_two_regular_root_three_private_lows ctx hH ha hIsol hm hCap hTwo hx h9 h7⟩

#print axioms rank_twelve_original_mixed_nine_seven_cuts
end Erdos151.Order67
