import Order67ThirteenHighWeightedLowCutoff
import Order67ThirteenHighTwelvePrivatePoolFromSplit
import Order67ThirteenHighTwelveThreeMarksNoWideEleven
import Order67ThirteenHighTwelveThreeMarksTenThree

/-! Remove the regular three-mark face and consume the positive-mark width restrictions. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTwelvePrivatePoolCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let m := (H.filter (fun z => spokes G H z = 8)).card
  RankTwelveSplitReservoirCuts G ∧
  (m = 3 → (∀ I : Finset (Fin 67), G.IsIndepSet I → (I ∩ H).card ≤ 10) ∧
    (∀ x ∈ H, bareDegree G x = 10 → spokes G H x = 4 ∨ spokes G H x = 5) ∧
    ¬ ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) ∧
  (1 ≤ m → m ≤ 2 → ∀ P : Finset (Fin 67), P ⊆ H → G.IsIndepSet P → P.card = 11 →
    G.IsIndepSet (H \ P : Finset (Fin 67)) ∧
    ∀ z ∈ H \ P, bareDegree G z = 11 ∧ PureAt G z ∧ G.degree z = 11)

theorem rank_twelve_original_private_pool_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelvePrivatePoolCuts G := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let m := (H.filter (fun z => spokes G H z = 8)).card
  have hH : H.card = 13 := hc
  have hLo (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLo,fun z _ => bare_low_spokes_le_eight hG hn hLo z⟩
  have hSplit := rank_twelve_original_split_reservoir_cuts hG hc hn ha
  refine ⟨hSplit,?_,AfterIsolation.original_few_marks_eleven_highs_omit_two_pure_elevens hG hc hn ha⟩
  intro hm
  change m = 3 at hm
  refine ⟨rank_twelve_original_three_marks_high_width_le_ten hG hc hn ha hm,?_,
    Reservoir.no_regular_marks_from_split hG hc hn ha hm⟩
  intro x hx hg
  have he := hSplit.2.2.1 hm x hx hg
  change 3 ≤ spokes G H x ∧ spokes G H x ≤ 5 at he
  have h3 := RankTwelveSupport.three_marks_no_grade_ten_three_spokes ctx hH ha
    (fun _ hz => (mem_filter.mp hz).2) (RankTwelveCrossing.thirteen_high_rank_twelve_eight_ten_empty hG hc hn ha)
    (AfterIsolation.original_graph_after_isolation hG hc hn ha (show 1 ≤ m by omega)) hm hx hg
  change spokes G H x ≠ 3 at h3
  change spokes G H x = 4 ∨ spokes G H x = 5
  omega

theorem safe_fourteen_of_thirteen_high_remaining_private_pool_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenPhysicalLowCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePrivatePoolCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_weighted_low_cuts excludeTen excludeEleven
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_private_pool_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_private_pool_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenPhysicalLowCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePrivatePoolCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_private_pool_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_twelve_original_private_pool_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_private_pool_cuts
#print axioms transversal_of_thirteen_high_remaining_private_pool_cuts
end Erdos151.Order67
