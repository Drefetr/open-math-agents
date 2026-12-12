import Order67ThirteenHighTenProofCatalogueCuts
import Order67ThirteenHighElevenProofCatalogueCuts
import Order67ThirteenHighTwelveProofCatalogueCuts

namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

theorem safe_fourteen_of_thirteen_high_remaining_proof_catalogue_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenProofCatalogueCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenProofCatalogueCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveProofCatalogueCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_positive_width_cuts
    (fun F hF hH hn ha _ => excludeTen F hF hH hn ha (rank_ten_original_proof_catalogue_cuts hF hH hn ha))
    (fun F hF hH hn ha _ => excludeEleven F hF hH hn ha (rank_eleven_original_proof_catalogue_cuts hF hH hn ha))
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_proof_catalogue_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_proof_catalogue_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenProofCatalogueCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenProofCatalogueCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveProofCatalogueCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_proof_catalogue_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms safe_fourteen_of_thirteen_high_remaining_proof_catalogue_cuts
#print axioms transversal_of_thirteen_high_remaining_proof_catalogue_cuts
end Erdos151.Order67
