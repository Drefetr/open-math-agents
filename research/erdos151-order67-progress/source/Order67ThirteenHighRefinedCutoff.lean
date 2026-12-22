import Order67AtMostThirteenHighReduction
import Order67ThirteenHighTwelveMarkReduction
import Order67ThirteenHighTenLowDegreeRowsOriginal
import Order67ThirteenHighElevenBareDegreeTenRound4
import Order67ThirteenHighTenMaximumEightProfile

/-! The safe-set and transversal cutoffs from the outstanding original-graph profiles. -/
namespace Erdos151.Order67
open Finset SimpleGraph

theorem safe_fourteen_of_thirteen_high_remaining_profiles
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → (∃ v, 8 ≤ bareDegree F v) → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → (∀ v, bareDegree F v ≤ 10) → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S := by
  apply safe_fourteen_at_thirteen_cutoff_of_middle_rank_exclusions _ hG hHigh
  intro F hF hCount hNo14 k hk hAlpha
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact excludeTen F hF hCount hNo14 hAlpha
      (RankTenJoint.thirteen_high_rank_ten_has_grade_at_least_eight hF hCount hNo14 hAlpha)
  · exact excludeEleven F hF hCount hNo14 hAlpha
      (thirteen_high_rank_eleven_bare_degree_le_ten_round4 hF hCount hNo14 hAlpha)
  · exact excludeTwelve F hF hCount hNo14 hAlpha (rank_twelve_original_mark_cases hF hCount hNo14 hAlpha)

theorem transversal_of_thirteen_high_remaining_profiles
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → (∃ v, 8 ≤ bareDegree F v) → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → (∀ v, bareDegree F v ≤ 10) → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_profiles excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms safe_fourteen_of_thirteen_high_remaining_profiles
#print axioms transversal_of_thirteen_high_remaining_profiles

theorem safe_fourteen_of_thirteen_high_remaining_maximum_profiles
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenMaximumCases F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → (∀ v, bareDegree F v ≤ 10) → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_profiles
    (fun F hf hc hn ha _ => excludeTen F hf hc hn ha (rank_ten_original_maximum_cases hf hc hn ha))
    excludeEleven excludeTwelve hG hHigh

theorem transversal_of_thirteen_high_remaining_maximum_profiles
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenMaximumCases F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → (∀ v, bareDegree F v ≤ 10) → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_maximum_profiles excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms safe_fourteen_of_thirteen_high_remaining_maximum_profiles
#print axioms transversal_of_thirteen_high_remaining_maximum_profiles
end Erdos151.Order67
