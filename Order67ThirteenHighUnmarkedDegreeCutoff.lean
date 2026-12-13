import Order67ThirteenHighEightContactCutoff
import Order67ThirteenHighTwelveThreeMarksNotTwoRegular

/-! Exclude the two-regular unmarked high graph at every mark count. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_unmarked_degree_ne_two {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    let M := H.filter fun z => spokes G H z = 8
    ∃ z ∈ H \ M, bareContacts G H z ≠ 2 := by
  intro H M
  have hBounds := rank_twelve_original_positive_mark_cases hG hc hn ha
  have hLo : 1 ≤ M.card := hBounds.2.1
  have hHi : M.card ≤ 3 := hBounds.2.2.1
  by_cases hTwo : M.card ≤ 2
  · exact AfterIsolation.rank_twelve_original_few_marks_not_two_regular hG hc hn ha hLo hTwo
  · exact AfterIsolation.rank_twelve_original_three_marks_not_two_regular hG hc hn ha (by change M.card = 3; omega)

def RankTwelveUnmarkedDegreeCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  let M := H.filter fun z => spokes G H z = 8
  RankTwelveMaximumWidthCuts G ∧ ∃ z ∈ H \ M, bareContacts G H z ≠ 2

theorem rank_twelve_original_unmarked_degree_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelveUnmarkedDegreeCuts G :=
  ⟨rank_twelve_original_maximum_width_cuts hG hc hn ha,rank_twelve_original_unmarked_degree_ne_two hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_unmarked_degree_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenEightContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveUnmarkedDegreeCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_eight_contact_cuts excludeTen excludeEleven
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_unmarked_degree_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_unmarked_degree_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenEightContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveUnmarkedDegreeCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_unmarked_degree_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_twelve_original_unmarked_degree_ne_two
#print axioms rank_twelve_original_unmarked_degree_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_unmarked_degree_cuts
#print axioms transversal_of_thirteen_high_remaining_unmarked_degree_cuts
end Erdos151.Order67
