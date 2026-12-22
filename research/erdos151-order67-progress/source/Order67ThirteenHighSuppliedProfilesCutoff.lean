import Order67ThirteenHighPositiveMarkCasesCutoff
import Order67ThirteenHighElevenFullWordCatalogue

/-! Use all 130 checked signed certificates on labelings of the actual thirteen highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph RankElevenLowWord
open scoped Classical

def RankElevenSuppliedProfileCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  RankElevenProofCatalogueCuts G ∧ ((∀ z ∈ H, bareDegree G z ≤ 9) →
    ∀ e : Fin 13 ↪ Fin 67, univ.map e = H → ∀ c ∈ suppliedProfiles, ¬ MatchesLabelledProfile G e c)

theorem rank_eleven_original_supplied_profile_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) : RankElevenSuppliedProfileCuts G :=
  ⟨rank_eleven_original_proof_catalogue_cuts hG hc hn ha,
    rank_eleven_original_supplied_profiles_impossible hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_supplied_profile_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenStarCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePositiveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_positive_mark_cases excludeTen
    (fun F hF hH hn ha _ => excludeEleven F hF hH hn ha (rank_eleven_original_supplied_profile_cuts hF hH hn ha))
    excludeTwelve hG hHigh

theorem transversal_of_thirteen_high_remaining_supplied_profile_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenStarCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePositiveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_supplied_profile_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_eleven_original_supplied_profile_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_supplied_profile_cuts
#print axioms transversal_of_thirteen_high_remaining_supplied_profile_cuts
end Erdos151.Order67
