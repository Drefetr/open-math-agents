import Order67ThirteenHighMarkDegreeCutoff
import Order67ThirteenHighTenEightNeighbourSaturation
import Order67ThirteenHighTwelveGradeElevenTwoSpokeGap
import Order67ThirteenHighTwelveThreeMarkRootedNineCore

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open scoped Classical

def RankTenNeighbourGradeCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  RankTenNeighbourContactCuts G ∧ ∀ x, bareDegree G x = 10 → bareContacts G H x = 8 →
    let P := H.filter (Bare G x)
    let B := ∑ z ∈ P, (bareDegree G z - 5)
    let L := ∑ z ∈ P, (AtMostFiveHigh.ordinaryContacts G (lows H) z - RankTenJoint.purity G z)
    B ≤ 27 ∧ (RankTenJoint.bareHighExcess G H (ManyHigh.bareRow G x) = 12 → B=27 ∧ 60 ≤ L ∧ L ≤ 61)

def RankTwelveGradeElevenGapCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  let M := H.filter fun z => spokes G H z=8
  RankTwelveMarkDegreeCuts G ∧
    (∀ x, bareDegree G x=11 → 1 ≤ M.card ∧ M.card ≤ 2 ∧ M.card+2 ≤ spokes G H x ∧
      spokes G H x ≤ 4 ∧ PureAt G x ∧ G.degree x=11) ∧
    (M.card=3 → ∃ (x : Fin 67) (k : Fin 1897) (e : Fin 9 ↪ Fin 67) (A : Finset (Fin 9)),
      x ∈ H \ M ∧ 6 ≤ spokes G H x ∧ bareDegree G x ≤ 9 ∧
      univ.map e = (H \ M).erase x ∧ (∀ i j, (atlasGraphAtNine k).Adj i j ↔ Bare G (e i) (e j)) ∧
      A.map e = H.filter (Bare G x) ∧ AtlasIndependentMask (atlasGraphAtNine k) A ∧ A.card ≤ 3 ∧
      ((∀ z ∈ H \ M, bareContacts G H z ≤ 3) → spokes G H x=7 ∧ A.card ≤ 2))

theorem rank_twelve_original_grade_eleven_gap_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum=12) : RankTwelveGradeElevenGapCuts G :=
  ⟨rank_twelve_original_mark_degree_cuts hG hc hn ha,
   fun _ hb => RankTwelveSupport.rank_twelve_original_grade_eleven_two_spoke_gap hG hc hn ha hb,
   HighCut.rank_twelve_original_three_marks_rooted_nine_core hG hc hn ha⟩

theorem rank_ten_original_neighbour_grade_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum=10) : RankTenNeighbourGradeCuts G :=
  ⟨rank_ten_original_neighbour_contact_cuts hG hc hn ha,
   RankTenJoint.rank_ten_original_eight_neighbours_grade_budget hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_grade_eleven_gap
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenNeighbourGradeCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveGradeElevenGapCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_mark_degree_cuts
    (fun F hF hH hn ha _ => excludeTen F hF hH hn ha (rank_ten_original_neighbour_grade_cuts hF hH hn ha))
    excludeEleven
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_grade_eleven_gap_cuts hF hH hn ha)) hG hc

theorem transversal_of_thirteen_high_remaining_grade_eleven_gap
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenNeighbourGradeCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveGradeElevenGapCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_grade_eleven_gap excludeTen excludeEleven excludeTwelve hG hc)

#print axioms rank_twelve_original_grade_eleven_gap_cuts
#print axioms rank_ten_original_neighbour_grade_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_grade_eleven_gap
#print axioms transversal_of_thirteen_high_remaining_grade_eleven_gap
end Erdos151.Order67
