import Order67ThirteenHighElevenWordLabelledExclusion
import Order67ThirteenHighElevenLowWord43Coverage

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Finset SimpleGraph RankTwelveWord
open scoped Classical

theorem rank_eleven_original_graph43_mixed_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (∀ z ∈ H, bareDegree G z ≤ 9) → ∀ e : Fin 13 ↪ Fin 67, univ.map e = H →
    (∀ i j : Fin 13, (row graph43.graph i).testBit j.val = true ↔ Bare G (e i) (e j)) →
    (∀ i : Fin 13, i.val ≠ 0 ↔ bareDegree G (e i) = 9) → False := by
  intro H hCap e hImg hAdj hGr
  obtain ⟨hL,hK,hB,hW⟩ := graph43_scores
  have hWord : ∀ i : Fin 13, graph43.nines.testBit i.val = true ↔ i.val ≠ 0 := by decide +kernel
  apply original_labelled_word_exclusion hG hc hn ha hB hW graph43_distinct_costs
    (fun s hs => graph43_all_masks hs) ?_ hCap e hImg hAdj (fun i => (hWord i).trans (hGr i))
  rw [hL,hK]
  decide

#print axioms rank_eleven_original_graph43_mixed_impossible
end Erdos151.Order67.RankElevenLowWord
