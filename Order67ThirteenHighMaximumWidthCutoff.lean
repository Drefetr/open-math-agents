import Order67ThirteenHighSuppliedProfilesCutoff
import Order67ThirteenHighTwelveGradeNineWidthSeven
import Order67ThirteenHighTwelveTwoMarksTenRegularExcluded
import Order67ThirteenHighTwelveCycleTenMixedExcluded

/-! Transfer the width and isolated-high restrictions to the cutoff on the original graph. -/
namespace Erdos151.Order67
open Finset SimpleGraph AfterIsolation
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTwelveMaximumWidthCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  let M := H.filter fun z => spokes G H z = 8
  RankTwelvePositiveMarkCases G ∧
    ((∀ z ∈ H, bareDegree G z ≤ 9) → ∀ I : Finset (Fin 67),
      G.IsIndepSet I → I.card = 12 → 7 ≤ (I ∩ H).card) ∧
    (M.card = 2 → ∀ t ∈ H \ M, bareContacts G H t = 0 →
      ∃ z ∈ H \ insert t M, bareContacts G H z ≠ 2) ∧
    (M.card = 3 → (∀ j ∈ H, spokes G H j ≠ 8 → bareContacts G H j = 2) →
      ∀ f : Fin 10 ↪ Fin 67, univ.image f = H \ M →
      (∀ i j, cycle10Adj i j → G.Adj (f i) (f j)) → False)

theorem rank_twelve_original_maximum_width_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelveMaximumWidthCuts G := by
  have h := rank_twelve_original_positive_mark_cases hG hc hn ha
  exact ⟨h,rank_twelve_original_positive_grade_nine_maximum_width_seven hG hc hn ha h.2.1,
    rank_twelve_original_two_marks_isolate_needs_another_exception hG hc hn ha,
    rank_twelve_original_two_regular_cycle_ten_impossible hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_maximum_width_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenStarCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMaximumWidthCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_supplied_profile_cuts excludeTen excludeEleven
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_maximum_width_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_maximum_width_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenStarCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMaximumWidthCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_maximum_width_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_twelve_original_maximum_width_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_maximum_width_cuts
#print axioms transversal_of_thirteen_high_remaining_maximum_width_cuts
end Erdos151.Order67
