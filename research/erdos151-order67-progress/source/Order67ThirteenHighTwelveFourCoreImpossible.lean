import Order67ThirteenHighTwelveActualCandidateRows
import Order67ThirteenHighTwelveCoreWords
import Order67ThirteenHighTwelvePackedRowsCorrect
import Order67ThirteenHighTwelveTally4Core0
import Order67ThirteenHighTwelveTally4Core1
import Order67ThirteenHighTwelveTally4Core2
import Order67ThirteenHighTwelveTally4Core3
import Order67ThirteenHighTwelveTally4Core4
import Order67ThirteenHighTwelveTally4Core5
import Order67ThirteenHighTwelveTally4Core6

/-! Exhaust every sorted cut on an omitted triangle-free core of order 4. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open scoped Classical

theorem four_core_actual_impossible (B : SimpleGraph (Fin 4)) (hB : B ∈ smallCoreList 4)
    (m : Fin 9 → Nat) (hm : Monotone m) (hb : ∀ j, m j < 2^4) :
    ¬ CutPossible (by decide : 4+9=13) B m := by
  intro hp
  obtain ⟨k,hWord⟩ := core_words_cover (by decide : 2 ≤ 4) (by decide : 4 ≤ 5) hB
  have hc := actual_cut_candidate_rows (by decide : 4+9=13) B m hm hb hWord hp
  apply cut_impossible_of_packed_coverage (by decide : 4 ≤ 5) hWord hc _ hp
  change Fin 7 at k
  fin_cases k
  · exact fun _ h => tally_4_0_covered h
  · exact fun _ h => tally_4_1_covered h
  · exact fun _ h => tally_4_2_covered h
  · exact fun _ h => tally_4_3_covered h
  · exact fun _ h => tally_4_4_covered h
  · exact fun _ h => tally_4_5_covered h
  · exact fun _ h => tally_4_6_covered h

#print axioms four_core_actual_impossible
end Erdos151.Order67.RankTwelveSupport
