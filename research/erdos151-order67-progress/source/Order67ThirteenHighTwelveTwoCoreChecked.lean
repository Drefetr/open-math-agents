import Order67ThirteenHighTwelveTwoCoreSlice00
import Order67ThirteenHighTwelveTwoCoreSlice01
import Order67ThirteenHighTwelveTwoCoreSlice02
import Order67ThirteenHighTwelveTwoCoreSlice10

import Order67ThirteenHighTwelveTwoCoreWordBridge

namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

theorem two_core_all_replays {d e b c : ℕ} (hValid : twoCodeAdmissible d e b c = true) :
    twoCodePass d e b c = false := by
  have hv := of_decide_eq_true hValid
  obtain ⟨hd,he,hw,hEq,_,_,_⟩ := hv
  let B : Fin 12 := ⟨b,by omega⟩
  let C : Fin 12 := ⟨c,by omega⟩
  have hh : twoCodeCheck d e b c = true := by
    interval_cases d
    · interval_cases e
      · exact two_core_slice_0_0 B C
      · exact two_core_slice_0_1 B C
      · exact two_core_slice_0_2 B C
    · have he0 : e = 0 := by omega
      subst e
      exact two_core_slice_1_0 B C
  simpa [twoCodeCheck,hValid] using hh

theorem two_core_impossible_of_valid {B : SimpleGraph (Fin 2)} {m : Fin 11 → ℕ}
    {d e b c : ℕ} (hValid : twoCodeAdmissible d e b c = true)
    (hB : ∀ i j : Fin 2, (row #[2*d,d] i).testBit j = true ↔ B.Adj i j)
    (hM : ∀ j, m j = twoCodeMask e b c j.val) : ¬ CutPossible (by decide : 2+11=13) B m :=
  two_core_impossible_of_code d e b c hB hM (two_core_all_replays hValid)

#print axioms two_core_all_replays
#print axioms two_core_impossible_of_valid
end Erdos151.Order67.RankTwelveSupport
