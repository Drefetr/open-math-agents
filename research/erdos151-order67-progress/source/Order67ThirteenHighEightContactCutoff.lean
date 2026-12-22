import Order67ThirteenHighMaximumWidthCutoff
import Order67ThirteenHighTenNineRootExcluded

/-! Include the grade-ten eight-contact ceiling in the two order-67 cutoff theorems. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

def RankTenEightContactCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  RankTenStarCuts G ∧ ∀ x, bareDegree G x = 10 → bareContacts G H x ≤ 8

theorem rank_ten_original_eight_contact_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) : RankTenEightContactCuts G :=
  ⟨rank_ten_original_star_cuts hG hc hn ha,RankTenJoint.rank_ten_original_grade_ten_high_contacts_le_eight hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_eight_contact_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenEightContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMaximumWidthCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_maximum_width_cuts
    (fun F hF hH hn ha _ => excludeTen F hF hH hn ha (rank_ten_original_eight_contact_cuts hF hH hn ha))
    excludeEleven excludeTwelve hG hHigh

theorem transversal_of_thirteen_high_remaining_eight_contact_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenEightContactCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveMaximumWidthCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_eight_contact_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_ten_original_eight_contact_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_eight_contact_cuts
#print axioms transversal_of_thirteen_high_remaining_eight_contact_cuts
end Erdos151.Order67
