import Order67ThirteenHighElevenRemainingProfiles
import Order67ThirteenHighElevenExactlyFiveHubsImpossible

/-! Rank-eleven counterexamples on the all-nine six-spoke face require six distinct hubs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def RankElevenResidualHubs (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
  RankElevenRemainingProfiles G ∧ ((∀ v ∈ H, spokes G H v ≤ 6) → (∀ v ∈ H, bareDegree G v = 9) →
    6 ≤ (H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6)).card)

theorem rank_eleven_original_residual_hubs {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 11) : RankElevenResidualHubs G := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  unfold RankElevenResidualHubs
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hg
    exact hv (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  exact ⟨rank_eleven_original_remaining_profiles hG hc hn ha,
    rank_eleven_all_grade_nine_six_spoke_hubs_at_least_six ctx hH ha⟩

#print axioms rank_eleven_original_residual_hubs
end Erdos151.Order67
