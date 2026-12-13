import Order67ThirteenHighSuppliedDegreeCutoff
import Order67ThirteenHighTenEightNeighbourParityShortage
import Order67ThirteenHighTenEightNeighbourEvenRows
import Order67ThirteenHighTenEightNeighbourExactColumns
import Order67ThirteenHighTwelveUnmarkedWidthBudget
import Order67ThirteenHighTwelveDiscardGraphOriginal
import Order67ThirteenHighTwelveSuppliedDrop107Impossible

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open RankTenJoint (bareHighExcess purity)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

def RankTenExactColumnCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
  RankTenExactEightRowCuts G ∧ ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
    let J := bareRow G x
    let P := H.filter (Bare G x)
    bareHighExcess G H J=12 →
    (∀ l ∉ H, l ∉ J → bareContacts G J l≤2) ∧
    (∀ y ∈ (H \ J).erase x, 2≤bareContacts G (J ∩ H) y → bareContacts G J y=bareContacts G (J ∩ H) y) ∧
    ((∑ z ∈ H \ J,(2-bareContacts G P z))+(P.filter fun y => bareContacts G H y%2=1).card+
      2*(∑ y ∈ P,(ordinaryContacts G (lows H) y-purity G y))≤122) ∧
    ((∑ y ∈ P,(ordinaryContacts G (lows H) y-purity G y))=61 →
      (∑ y ∈ P,bareContacts G H y)=22 ∧ (∀ y ∈ P, bareContacts G H y=2 ∨ bareContacts G H y=4) ∧
      (P.filter fun y => bareContacts G H y=4).card=3 ∧ (P.filter fun y => bareContacts G H y=2).card=5)

def RankTwelveMarkedDiscardCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun v => 6≤bareDegree G v
  let M := H.filter fun v => spokes G H v=8
  RankTwelvePositiveProfileCuts G ∧
    ((∀ I : Finset (Fin 67), G.IsIndepSet I → ((I ∩ H) \ M).card+M.card≤10) ∧
      (∀ x ∈ H,bareContacts G H x+M.card≤10)) ∧
    (∀ (p : RankTwelveProfile.Profile) (t : RankTwelveProfile.DiscardTable),
      RankTwelveProfile.DiscardStatic p t → RankTwelveProfile.DiscardInterval p t 0 8192 →
        ¬RankTwelveProfile.Realizes G H p) ∧
    ¬RankTwelveProfile.Realizes G H (RankTwelveProfile.suppliedProfiles[107]?.getD default)

theorem rank_ten_original_exact_column_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) : RankTenExactColumnCuts G := by
  refine ⟨rank_ten_original_exact_eight_row_cuts hG hc hn ha,?_⟩
  intro x h10 h8
  dsimp only
  intro hE
  have h := RankTenJoint.rank_ten_original_eight_neighbours_exact_columns hG hc hn ha x h10 h8 hE
  exact ⟨h.1,h.2,RankTenJoint.rank_ten_original_eight_neighbours_shortage_and_parity hG hc hn ha x h10 h8 hE,
    RankTenJoint.rank_ten_original_eight_neighbours_top_low_score hG hc hn ha x h10 h8 hE⟩

theorem rank_twelve_original_marked_discard_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=12) : RankTwelveMarkedDiscardCuts G :=
  ⟨rank_twelve_original_positive_profile_cuts hG hc hn ha,
   AfterIsolation.rank_twelve_original_unmarked_width_budget hG hc hn ha
     (rank_twelve_original_positive_mark_cases hG hc hn ha).2.1,
   (fun _ _ hs hw => RankTwelveProfile.original_discard_table_impossible hG hc hn ha hs hw),
   RankTwelveProfile.rank_twelve_original_supplied_107_impossible hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_marked_discard
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → RankTenExactColumnCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → RankTwelveMarkedDiscardCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : ∃ S, 14≤S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_positive_profiles
    (fun F hF hc hn ha _ => excludeTen F hF hc hn ha (rank_ten_original_exact_column_cuts hF hc hn ha))
    excludeEleven
    (fun F hF hc hn ha _ => excludeTwelve F hF hc hn ha (rank_twelve_original_marked_discard_cuts hF hc hn ha)) hG hc

theorem transversal_of_thirteen_high_remaining_marked_discard
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=10 → RankTenExactColumnCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=11 → RankElevenSuppliedProfileCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F=13 →
      (∀ S, Safe F S → S.card≤13) → F.indepNum=12 → RankTwelveMarkedDiscardCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hc : highCount G≤13) : G.cliqueTransversalNumber≤53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_marked_discard excludeTen excludeEleven excludeTwelve hG hc)

#print axioms rank_ten_original_exact_column_cuts
#print axioms rank_twelve_original_marked_discard_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_marked_discard
#print axioms transversal_of_thirteen_high_remaining_marked_discard
end Erdos151.Order67
