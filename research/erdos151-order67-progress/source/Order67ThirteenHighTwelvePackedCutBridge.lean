import Order67ThirteenHighTwelvePackedCut
import Order67ThirteenHighTwelveCutWordReplay
import Order67ThirteenHighTwelveWordIntervalProof

namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

theorem not_cut_possible_of_packed_check {r w : ℕ} {hw : r+w=13}
    {B : SimpleGraph (Fin r)} {m : Fin w → ℕ} {core inside picks : ℕ}
    (hB : ∀ i j, (packedMask core i.val).testBit j.val = true ↔ B.Adj i j)
    (hM : ∀ j, m j = packedMask inside j.val)
    (hCheck : packedCutCheck r core inside picks = true) : ¬ CutPossible hw B m := by
  have hRows : RowsFor (fun i => row (packedCutRows r core inside) i) (indexedCut hw B m) := by
    apply cutWords_correct
    · intro i j
      rw [unpackMasks,row_ofFn _ i]
      exact hB i j
    · intro j
      have hW : 13-r = w := by omega
      rw [hW,unpackMasks,row_ofFn _ j,hM j]
  apply cut_impossible_of_word_replay hw hRows (fun _ x b => fastRoot_of_word x b)
    (packedSteps 4 picks) _ (selectedCut_word hw)
  simpa only [packedCutCheck,Bool.not_eq_true'] using hCheck

#print axioms not_cut_possible_of_packed_check
end Erdos151.Order67.RankTwelveSupport
