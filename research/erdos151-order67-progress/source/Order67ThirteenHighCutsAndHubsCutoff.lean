import Order67ThirteenHighShapeCutoff
import Order67ThirteenHighElevenResidualHubs
import Order67ThirteenHighTwelveRefinedMarkCases

/-! The three remaining original-graph exclusions after the width-ten and five-hub proofs. -/
namespace Erdos151.Order67
open Finset SimpleGraph

theorem safe_fourteen_of_thirteen_high_remaining_cuts_and_hubs
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenRemainingShapes F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenResidualHubs F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveResidualCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_shapes excludeTen
    (fun F hF hH hn ha _ => excludeEleven F hF hH hn ha (rank_eleven_original_residual_hubs hF hH hn ha))
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_residual_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_cuts_and_hubs
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenRemainingShapes F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenResidualHubs F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveResidualCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_cuts_and_hubs excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms safe_fourteen_of_thirteen_high_remaining_cuts_and_hubs
#print axioms transversal_of_thirteen_high_remaining_cuts_and_hubs
end Erdos151.Order67
