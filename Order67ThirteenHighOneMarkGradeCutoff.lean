import Order67ThirteenHighUnmarkedDegreeCutoff
import Order67ThirteenHighTwelveOneMarkGradeNineExcluded

/-! With one mark the original graph contains a high of bare grade at least ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTwelveOneMarkGradeCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  let M := H.filter fun z => spokes G H z=8
  RankTwelveUnmarkedDegreeCuts G ∧
    (M.card=1 → ∃ z ∈ H, 10 ≤ bareDegree G z)

theorem rank_twelve_original_one_mark_grade_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelveOneMarkGradeCuts G :=
  ⟨rank_twelve_original_unmarked_degree_cuts hG hc hn ha,
    AfterIsolation.rank_twelve_original_one_mark_needs_grade_ten hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_one_mark_grade_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenEightContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveOneMarkGradeCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_unmarked_degree_cuts excludeTen excludeEleven
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_one_mark_grade_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_one_mark_grade_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenEightContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveOneMarkGradeCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_one_mark_grade_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_twelve_original_one_mark_grade_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_one_mark_grade_cuts
#print axioms transversal_of_thirteen_high_remaining_one_mark_grade_cuts
end Erdos151.Order67
