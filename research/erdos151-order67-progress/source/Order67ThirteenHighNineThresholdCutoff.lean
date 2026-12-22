import Order67ThirteenHighRefinedCutoff
import Order67ThirteenHighTenGradeAtLeastNineLuna
import Order67ThirteenHighElevenRemainingProfiles

/-! Consume the original rank-ten grade-nine threshold and the remaining rank-eleven/twelve cases. -/
namespace Erdos151.Order67
open Finset SimpleGraph

theorem safe_fourteen_of_thirteen_high_remaining_nine_threshold
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → (∃ v, 9 ≤ bareDegree F v) → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenRemainingProfiles F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_profiles
    (fun F hf hc hn ha _ => excludeTen F hf hc hn ha
      (RankTenLowDegreeLuna.thirteen_high_rank_ten_has_grade_at_least_nine hf hc hn ha))
    (fun F hf hc hn ha _ => excludeEleven F hf hc hn ha (rank_eleven_original_remaining_profiles hf hc hn ha))
    excludeTwelve hG hHigh

theorem transversal_of_thirteen_high_remaining_nine_threshold
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → (∃ v, 9 ≤ bareDegree F v) → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenRemainingProfiles F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_nine_threshold excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms safe_fourteen_of_thirteen_high_remaining_nine_threshold
#print axioms transversal_of_thirteen_high_remaining_nine_threshold
end Erdos151.Order67
