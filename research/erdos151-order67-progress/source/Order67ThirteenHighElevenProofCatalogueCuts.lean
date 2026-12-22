import Order67ThirteenHighPositiveWidthCutoff
import Order67ThirteenHighElevenLowWord43Excluded
import Order67ThirteenHighElevenGraph65Excluded
import Order67ThirteenHighElevenWordCatalogueOriginal

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankElevenLowWord
open RankTwelveWord (row)
open scoped Classical

def RankElevenProofCatalogueCuts (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
  RankElevenCheckedWordCuts G ∧ ((∀ z ∈ H, bareDegree G z ≤ 9) → ∀ e : Fin 13 ↪ Fin 67,
    univ.map e = H →
    (∀ c ∈ profileCatalogue0, ¬ MatchesLabelledProfile G e c) ∧
    ((∀ i j : Fin 13, (row graph43.graph i).testBit j.val = true ↔ Bare G (e i) (e j)) →
      (∀ i : Fin 13, i.val ≠ 0 ↔ bareDegree G (e i) = 9) → False) ∧
    ((∀ i j : Fin 13, (row profile65N8184.graph i).testBit j.val = true ↔ Bare G (e i) (e j)) →
      (∀ i : Fin 13, 3 ≤ i.val → bareDegree G (e i) = 9) → False))

theorem rank_eleven_original_proof_catalogue_cuts {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) : RankElevenProofCatalogueCuts G := by
  refine ⟨rank_eleven_original_checked_word_cuts hG hc hn ha,?_⟩
  intro hCap e he
  exact ⟨rank_eleven_original_first_sixteen_impossible hG hc hn ha hCap e he,
    rank_eleven_original_graph43_mixed_impossible hG hc hn ha hCap e he,
    rank_eleven_original_graph65_mixed_impossible hG hc hn ha hCap e he⟩

#print axioms rank_eleven_original_proof_catalogue_cuts
end Erdos151.Order67
