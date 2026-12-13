import Order67ThirteenHighTwelveActualCandidateRows
import Order67ThirteenHighTwelveCoreWords
import Order67ThirteenHighTwelvePackedRowsCorrect
import Order67ThirteenHighTwelveTally5Core0
import Order67ThirteenHighTwelveTally5Core1
import Order67ThirteenHighTwelveTally5Core2
import Order67ThirteenHighTwelveTally5Core3
import Order67ThirteenHighTwelveTally5Core4
import Order67ThirteenHighTwelveTally5Core5
import Order67ThirteenHighTwelveTally5Core6
import Order67ThirteenHighTwelveTally5Core7
import Order67ThirteenHighTwelveTally5Core8
import Order67ThirteenHighTwelveTally5Core9
import Order67ThirteenHighTwelveTally5Core10
import Order67ThirteenHighTwelveTally5Core11
import Order67ThirteenHighTwelveTally5Core12
import Order67ThirteenHighTwelveTally5Core13

/-! Exhaust every sorted cut on an omitted triangle-free core of order 5. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open scoped Classical

theorem five_core_actual_impossible (B : SimpleGraph (Fin 5)) (hB : B ∈ smallCoreList 5)
    (m : Fin 8 → Nat) (hm : Monotone m) (hb : ∀ j, m j < 2^5) :
    ¬ CutPossible (by decide : 5+8=13) B m := by
  intro hp
  obtain ⟨k,hWord⟩ := core_words_cover (by decide : 2 ≤ 5) (by decide : 5 ≤ 5) hB
  have hc := actual_cut_candidate_rows (by decide : 5+8=13) B m hm hb hWord hp
  apply cut_impossible_of_packed_coverage (by decide : 5 ≤ 5) hWord hc _ hp
  change Fin 14 at k
  fin_cases k
  · exact fun _ h => tally_5_0_covered h
  · exact fun _ h => tally_5_1_covered h
  · exact fun _ h => tally_5_2_covered h
  · exact fun _ h => tally_5_3_covered h
  · exact fun _ h => tally_5_4_covered h
  · exact fun _ h => tally_5_5_covered h
  · exact fun _ h => tally_5_6_covered h
  · exact fun _ h => tally_5_7_covered h
  · exact fun _ h => tally_5_8_covered h
  · exact fun _ h => tally_5_9_covered h
  · exact fun _ h => tally_5_10_covered h
  · exact fun _ h => tally_5_11_covered h
  · exact fun _ h => tally_5_12_covered h
  · exact fun _ h => tally_5_13_covered h

#print axioms five_core_actual_impossible
end Erdos151.Order67.RankTwelveSupport
