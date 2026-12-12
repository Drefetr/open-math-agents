import Order67ThirteenHighMixedPoolCutoff
import Order67ThirteenHighElevenLowWord101Excluded
import Order67ThirteenHighTwelveTallPairExcluded
import Order67ThirteenHighTwelveFewRegularExcluded

/-! A checked numerical witness is incompatible with the original rank-eleven graph. Positive marks exclude eleven independent highs at rank twelve. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveSupport (RowsFor setWord)
open RankElevenLowWord
open RankTwelveWord (row)
open RankTenJoint (selectedLabels)
open scoped Classical

def RankElevenCheckedWordCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  let Y := H.filter fun z => bareDegree G z = 9
  RankElevenLabeledLowCuts G ∧ ((∀ z ∈ H, bareDegree G z ≤ 9) →
    ∀ (c : Certificate) (F : SimpleGraph (Fin 13)) (e : Fin 13 ↪ Fin 67),
    univ.map e = H → (∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) →
    RowsFor (fun i => row c.graph i) F → c.nines = setWord (selectedLabels e Y) →
    weightsOK c = true → distinctCosts c → (∀ s < 8192, rowsCover c s = true) →
    (∀ m < 8192, lowMaskOK c m = true) → lowerScore c ≤ 54*(c.cap : ℤ)) ∧
    ((∀ z ∈ H, bareDegree G z = 9) → ∀ e : Fin 13 ↪ Fin 67, univ.map e = H →
      (∀ i j : Fin 13, (row graph101.graph i).testBit j.val = true ↔ Bare G (e i) (e j)) → False)

theorem rank_eleven_original_checked_word_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) : RankElevenCheckedWordCuts G := by
  refine ⟨rank_eleven_original_labeled_low_cuts hG hc hn ha,?_,
    rank_eleven_original_all_nine_graph101_impossible hG hc hn ha⟩
  intro h9 c F e hImg hAdj hRows hY hw hd hCov hMask
  exact le_of_not_gt (original_strict_word_certificate_impossible hG hc hn ha h9 hImg hAdj hRows hY hw hd hCov hMask)

def RankTwelvePositiveWidthCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
  let M := H.filter (fun z => spokes G H z = 8)
  RankTwelveMixedPoolCuts G ∧ (1 ≤ M.card →
    ∀ I : Finset (Fin 67), G.IsIndepSet I → (I ∩ H).card ≤ 10) ∧
    (1 ≤ M.card → M.card ≤ 2 → ∃ z ∈ H \ M, bareContacts G H z ≠ 2)

theorem rank_twelve_original_positive_width_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelvePositiveWidthCuts G :=
  ⟨rank_twelve_original_mixed_pool_cuts hG hc hn ha,
    RankTwelveSupport.rank_twelve_original_positive_high_width_le_ten hG hc hn ha,
    AfterIsolation.rank_twelve_original_few_marks_not_two_regular hG hc hn ha⟩

theorem safe_fourteen_of_thirteen_high_remaining_positive_width_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenCheckedWordCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePositiveWidthCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_mixed_pool_cuts excludeTen
    (fun F hF hH hn ha _ => excludeEleven F hF hH hn ha (rank_eleven_original_checked_word_cuts hF hH hn ha))
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_positive_width_cuts hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_positive_width_cuts
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenJointRootCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenCheckedWordCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePositiveWidthCuts F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_positive_width_cuts excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_eleven_original_checked_word_cuts
#print axioms rank_twelve_original_positive_width_cuts
#print axioms safe_fourteen_of_thirteen_high_remaining_positive_width_cuts
#print axioms transversal_of_thirteen_high_remaining_positive_width_cuts
end Erdos151.Order67
