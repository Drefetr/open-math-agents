import Order67ThirteenHighTwelveTwoCoreTraceData
import Order67ThirteenHighTwelveCutWordReplay
import Order67ThirteenHighTwelveWordIntervalProof

/-! A certified two-core trace contradicts the actual sorted-cut obligation. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

theorem two_core_impossible_of_code {B : SimpleGraph (Fin 2)} {m : Fin 11 → ℕ}
    (d e b c : ℕ)
    (hB : ∀ i j : Fin 2, (row #[2*d,d] i).testBit j = true ↔ B.Adj i j)
    (hM : ∀ j, m j = twoCodeMask e b c j.val)
    (hReject : twoCodePass d e b c = false) : ¬ CutPossible (by decide : 2+11=13) B m := by
  have hIn (j : Fin 11) : row (twoCodeInside e b c) j = m j := by
    rw [twoCodeInside,row_ofFn _ j,hM j]
  have h := cutWords_correct (by decide : 2+11=13) #[2*d,d] (twoCodeInside e b c) m hB hIn
  exact cut_impossible_of_word_replay (by decide : 2+11=13) h
    (fun _ x g => fastRoot_of_word x g) (twoCodeTrace d e b c) 8188
    (selectedCut_word (by decide : 2+11=13)) hReject

#print axioms two_core_impossible_of_code
end Erdos151.Order67.RankTwelveSupport
