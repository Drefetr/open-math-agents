import Order67ThirteenHighGradeElevenGapCutoff
import Order67ThirteenHighTwelveSuppliedProfileOriginal
import Order67ThirteenHighTenEightNeighbourExactRow

/-! Retain the exact rank-ten extremal row and the checked screen of all 134 supplied rank-twelve profiles. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def RankTwelvePositiveProfileCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  RankTwelveGradeElevenGapCuts G ∧ ∀ k : Fin 134,
    RankTwelveProfile.Realizes G H (RankTwelveProfile.suppliedProfiles[k.val]?.getD default) →
    k.val ∈ RankTwelveProfile.remainingIndices

def RankTenExactEightRowCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  RankTenNeighbourGradeCuts G ∧ ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let J := ManyHigh.bareRow G x
    RankTenJoint.bareHighExcess G H J=12 →
    ElevenHighThirteen.effective G J=63 ∧ (∑ z ∈ J,bareDegree G z)=77 ∧
    (∑ z ∈ univ \ J,(bareContacts G J z-2))=14 ∧ (J \ H).card=2 ∧
      ∀ l ∈ J \ H, bareDegree G l=5

theorem rank_twelve_original_positive_profile_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=12) : RankTwelvePositiveProfileCuts G :=
  ⟨rank_twelve_original_grade_eleven_gap_cuts hG hc hn ha,
    RankTwelveProfile.rank_twelve_original_supplied_profile_degree_reduction hG hc hn ha⟩

theorem rank_ten_original_exact_eight_row_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=10) : RankTenExactEightRowCuts G :=
  ⟨rank_ten_original_neighbour_grade_cuts hG hc hn ha,
    RankTenJoint.rank_ten_original_eight_neighbours_exact_row hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_positive_profiles
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenExactEightRowCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePositiveProfileCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_grade_eleven_gap
    (fun F hF hH hn ha _ => excludeTen F hF hH hn ha (rank_ten_original_exact_eight_row_cuts hF hH hn ha))
    excludeEleven
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_positive_profile_cuts hF hH hn ha)) hG hc

theorem transversal_of_thirteen_high_remaining_positive_profiles
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenExactEightRowCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePositiveProfileCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_positive_profiles excludeTen excludeEleven excludeTwelve hG hc)

#print axioms rank_twelve_original_positive_profile_cuts
#print axioms rank_ten_original_exact_eight_row_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_positive_profiles
#print axioms transversal_of_thirteen_high_remaining_positive_profiles
end Erdos151.Order67
