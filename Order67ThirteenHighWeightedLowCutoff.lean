import Order67ThirteenHighSplitReservoirCutoff
import Order67ThirteenHighElevenSixHubCycleExcluded
import Order67ThirteenHighElevenWeightedLowCertificate
import Order67ThirteenHighElevenLocalTenPureNineCap

/-! Consume the rank-eleven physical-low certificate, local purity and hub restrictions. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open RankElevenLowIncidence
open scoped Classical

def RankElevenPhysicalLowCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let Y := H.filter (fun z => bareDegree G z = 9)
  let P := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 6)
  RankElevenLeafCuts G ∧
  ((∀ z ∈ H, bareDegree G z ≤ 9) → ∀ w : Weights, w.Valid G H Y →
    (∑ j ∈ H, (w.base j : ℤ) * minSpokes G H Y j) + (∑ i ∈ Y, w.credit i) ≤ 54*(w.cap : ℤ)) ∧
  (∀ p, bareDegree G p = 10 → OrdinaryLocal G (bareRow G p) →
    ((bareRow G p).filter (fun z => PureAt G z ∧ bareDegree G z = 9)).card ≤ 5) ∧
  ((∀ z ∈ H, spokes G H z ≤ 6) → (∀ z ∈ H, bareDegree G z = 9) → P.card = 6 →
    (∀ p ∈ P, (P.filter (Bare G p)).card = 2) →
    ¬ ∀ A : Finset (Fin 67), A ⊆ P → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Bare G x y) → A.card ≤ 3)

theorem rank_eleven_original_physical_low_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 11) : RankElevenPhysicalLowCuts G := by
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  have hH : H.card = 13 := hc
  have hl (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hBig
    exact hz (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hl,fun v _ => bare_low_spokes_le_eight hG hn hl v⟩
  exact ⟨rank_eleven_original_leaf_cuts hG hc hn ha,original_weighted_low_budget hG hc hn ha,
    fun _ hp hLoc => RankElevenLastShape.local_bare_ten_pure_nines_at_most_five hG hn hp hLoc,
    fun hSp h9 h6 hd hi => rank_eleven_exact_six_hub_cycle_impossible ctx hH ha hSp h9 h6 hd hi⟩

theorem safe_fourteen_of_thirteen_high_remaining_weighted_low_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenPhysicalLowCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveSplitReservoirCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_split_reservoir_cuts excludeTen
    (fun F hF hH hn ha _ => excludeEleven F hF hH hn ha (rank_eleven_original_physical_low_cuts hF hH hn ha))
    excludeTwelve hG hHigh


theorem transversal_of_thirteen_high_remaining_weighted_low_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenPhysicalLowCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelveSplitReservoirCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_weighted_low_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_eleven_original_physical_low_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_weighted_low_cuts
#print axioms transversal_of_thirteen_high_remaining_weighted_low_cuts
end Erdos151.Order67
