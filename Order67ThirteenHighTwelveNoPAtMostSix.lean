import Order67ThirteenHighTwelveNoPAtMostSeven
import Order67ThirteenHighTwelveNoPSevenMixedFinish

/-! Bind the seven-mark exclusion to the original rank-twelve counterexample. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem thirteen_high_rank_twelve_eight_spoke_count_le_six
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun x => spokes G H x = 8)).card ≤ 6 := by
  intro H
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hSp (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 :=
    bare_low_spokes_le_eight hG hNo14 hLow v
  let U := H.filter (fun x => spokes G H x = 8)
  have hSeven : U.card ≤ 7 :=
    thirteen_high_rank_twelve_eight_spoke_count_le_seven hG hHigh hNo14 hAlpha
  change U.card ≤ 6
  by_contra! h
  exact ThirteenHighThirteen.rank_twelve_no_p_seven_eight_spoke_hubs_impossible
    ⟨hG,hNo14,by omega,hLow,hSp⟩ hH hAlpha
    (RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hHigh hNo14 hAlpha)
    (by omega : U.card = 7)

#print axioms thirteen_high_rank_twelve_eight_spoke_count_le_six
end Erdos151.Order67
