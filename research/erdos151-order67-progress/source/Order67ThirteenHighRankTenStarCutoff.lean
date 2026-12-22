import Order67ThirteenHighProofCatalogueCutoff
import Order67ThirteenHighTenRootedTenExcluded
import Order67ThirteenHighTenNineNeighbourScores

/-! Conditional order-67 cutoffs using the original nine-contact ceiling and its grade-ten row bound. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def RankTenStarCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  RankTenJointRootCuts G ∧ (∀ x, bareContacts G H x ≤ 9) ∧
    ∀ x, bareDegree G x = 10 → bareContacts G H x = 9 →
      let P := H.filter (Bare G x)
      (P.filter (fun y => bareContacts G H y = 2)).card +
        4*(P.filter (fun y => 3 ≤ bareContacts G H y)).card ≤ 13

theorem rank_ten_original_star_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) : RankTenStarCuts G :=
  ⟨rank_ten_original_joint_root_cuts hG hc hn ha,
    RankTenJoint.rank_ten_original_bare_high_contacts_le_nine hG hc hn ha,
    RankTenJoint.rank_ten_original_nine_neighbours_contact_counts hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_star_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenStarCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenProofCatalogueCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveProofCatalogueCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_proof_catalogue_cuts
    (fun F hF hH hn ha _ => excludeTen F hF hH hn ha (rank_ten_original_star_cuts hF hH hn ha))
    excludeEleven excludeTwelve hG hHigh

theorem transversal_of_thirteen_high_remaining_star_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenStarCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenProofCatalogueCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveProofCatalogueCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_star_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_ten_original_star_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_star_cuts
#print axioms transversal_of_thirteen_high_remaining_star_cuts
end Erdos151.Order67
