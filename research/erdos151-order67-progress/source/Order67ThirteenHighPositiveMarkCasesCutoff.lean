import Order67ThirteenHighRankTenStarCutoff
import Order67ThirteenHighTwelveZeroMarksImpossible
import Order67ThirteenHighTwelvePoolFifteenHighCaller

/-! Reduce rank twelve to one, two or three actual marks, with no high-shape premise. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

def RankTwelvePositiveMarkCases (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  let M := H.filter fun z => spokes G H z = 8
  RankTwelveProofCatalogueCuts G ∧ 1 ≤ M.card ∧ M.card ≤ 3 ∧
    (∀ I : Finset (Fin 67), G.IsIndepSet I → (I ∩ H).card ≤ 10) ∧ HighCut.PositiveNineCorePresentation G H ∧
    ∀ S : Finset (Fin 67), S ⊆ H → G.IsIndepSet S → S.card = 8 →
      39 ≤ ((univ \ H).filter fun z => ∃ v ∈ S, G.Adj v z).card

theorem rank_twelve_original_positive_mark_cases {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) : RankTwelvePositiveMarkCases G := by
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  let M := H.filter fun z => spokes G H z = 8
  obtain ⟨x,hx,h8⟩ := RankTwelveSupport.rank_twelve_exists_eight_spoke_high hG hc hn ha
  have hm : 1 ≤ M.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h8⟩⟩
  exact ⟨rank_twelve_original_proof_catalogue_cuts hG hc hn ha,hm,
    thirteen_high_rank_twelve_eight_spoke_count_le_three hG hc hn ha,
    RankTwelveSupport.rank_twelve_original_positive_high_width_le_ten hG hc hn ha hm,
    HighCut.rank_twelve_original_positive_nine_core hG hc hn ha hm,
    fun _ hS hI h8 => (Reservoir.thirteen_high_eight_support_missed_lows_at_most_fifteen hG hn ha hc hS hI h8).2⟩

theorem safe_fourteen_of_thirteen_high_remaining_positive_mark_cases
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenStarCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenProofCatalogueCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePositiveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : ∃ S, 14 ≤ S.card ∧ Safe G S :=
  safe_fourteen_of_thirteen_high_remaining_star_cuts excludeTen excludeEleven
    (fun F hF hH hn ha _ => excludeTwelve F hF hH hn ha (rank_twelve_original_positive_mark_cases hF hH hn ha))
    hG hHigh

theorem transversal_of_thirteen_high_remaining_positive_mark_cases
    (excludeTen : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 10 → RankTenStarCuts F → False)
    (excludeEleven : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 11 → RankElevenProofCatalogueCuts F → False)
    (excludeTwelve : ∀ F : SimpleGraph (Fin 67), F.CliqueFree 4 → highCount F = 13 →
      (∀ S, Safe F S → S.card ≤ 13) → F.indepNum = 12 → RankTwelvePositiveMarkCases F → False)
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G ≤ 13) : G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) hG (by decide)).mp
    (safe_fourteen_of_thirteen_high_remaining_positive_mark_cases excludeTen excludeEleven excludeTwelve hG hHigh)

#print axioms rank_twelve_original_positive_mark_cases
#print axioms safe_fourteen_of_thirteen_high_remaining_positive_mark_cases
#print axioms transversal_of_thirteen_high_remaining_positive_mark_cases
end Erdos151.Order67
