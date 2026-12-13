import Order67ThirteenHighTwelveFourIsolateTransfer
import Order67ThirteenHighPositiveMarkCasesCutoff

/-! Four high bare-isolates in an original counterexample force a surviving order-nine atlas row. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_four_isolates_need_survivor {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    4 ≤ (H.filter fun z => bareContacts G H z=0).card →
      ∃ k : Fin 1897, ∀ p, firstMarkReplay (nineExpectedRows k) p=false := by
  intro H h4
  let M := H.filter fun z => spokes G H z=8
  have hp := rank_twelve_original_positive_mark_cases hG hc hn ha
  have hm : 1 ≤ M.card := hp.2.1
  have hm3 : M.card ≤ 3 := hp.2.2.1
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hCard : H.card=13 := hc
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  exact four_bare_isolates_require_first_mark_survivor ctx hc ha (fun _ hz => (mem_filter.mp hz).2)
    (AfterIsolation.original_graph_after_isolation hG hc hn ha hm) hm hm3 h4

#print axioms rank_twelve_original_four_isolates_need_survivor
end Erdos151.Order67.RankTwelveSupport
