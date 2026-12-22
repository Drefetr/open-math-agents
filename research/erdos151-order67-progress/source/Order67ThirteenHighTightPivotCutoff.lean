import Order67ThirteenHighCertifiedDiscardCutoff
import Order67ThirteenHighTenEightExcessExcluded
import Order67ThirteenHighTwelveDiscard118Original
import Order67ThirteenHighTwelveMaximumOrbitOriginal

/-! Original rank-ten pivot and rank-twelve survivor constraints at the cutoff. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTenTightPivotCuts (G : SimpleGraph (Fin 67)) : Prop :=
  RankTenOrdinaryCoverageCuts G ∧
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 → RankTenJoint.bareHighExcess G H (bareRow G x)≤11 ∧
      (∑ y∈H.filter (Bare G x),(bareDegree G y-5))≤26

def RankTwelveRootedSurvivorCuts (G : SimpleGraph (Fin 67)) : Prop :=
  RankTwelveCertifiedDiscardCuts G ∧
    let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
    (¬RankTwelveProfile.Realizes G H (RankTwelveProfile.suppliedProfiles[118]?.getD default)) ∧
      ((H.filter fun v => spokes G H v=8).card=3 → (∃ y∈H, 4≤bareContacts G H y) →
      ∃ (k : Fin 1897) (m : Fin 512),
        RankTwelveSupport.highMaximumEligible (RankTwelveSupport.nineExpectedRows k) m = true ∧
        (∀ v∈H, bareContacts G H v≤RankTwelveWord.pop13 m) ∧
        ∀ target code, RankTwelveSupport.OrbitCompatible (RankTwelveSupport.nineExpectedRows k) m target code →
          ∀ p, RankTwelveSupport.maxRootMarkReplay (RankTwelveSupport.nineExpectedRows k) target p=false)

theorem safe_fourteen_of_thirteen_high_remaining_tight_pivot
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → RankTenTightPivotCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → RankElevenOrdinaryCoverageCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → RankTwelveRootedSurvivorCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S := by
  apply safe_fourteen_of_thirteen_high_remaining_certified_discard ?_ excludeEleven ?_ hG hc
  · intro F hf hc hn ha cuts
    exact excludeTen F hf hc hn ha ⟨cuts,fun x hx h8 => ⟨
      RankTenJoint.rank_ten_original_eight_neighbours_high_excess_le_eleven hf hc hn ha x hx h8,
      RankTenJoint.rank_ten_original_eight_neighbour_grades_le_twenty_six hf hc hn ha x hx h8⟩⟩
  · intro F hf hc hn ha cuts
    exact excludeTwelve F hf hc hn ha ⟨cuts,RankTwelveProfile.original_supplied_discard_118_impossible hf hc hn ha,
      RankTwelveSupport.rank_twelve_original_maximum_root_orbit_survivor hf hc hn ha⟩

theorem transversal_of_thirteen_high_remaining_tight_pivot
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → RankTenTightPivotCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → RankElevenOrdinaryCoverageCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → RankTwelveRootedSurvivorCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k:=14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_tight_pivot excludeTen excludeEleven excludeTwelve hG hc)

#print axioms safe_fourteen_of_thirteen_high_remaining_tight_pivot
#print axioms transversal_of_thirteen_high_remaining_tight_pivot
end Erdos151.Order67
