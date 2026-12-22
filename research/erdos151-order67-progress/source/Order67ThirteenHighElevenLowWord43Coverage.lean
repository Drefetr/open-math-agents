import Mathlib.Tactic.IntervalCases
import Order67ThirteenHighElevenLowWord43Part0
import Order67ThirteenHighElevenLowWord43Part1
import Order67ThirteenHighElevenLowWord43Part2
import Order67ThirteenHighElevenLowWord43Part3
import Order67ThirteenHighElevenLowWord43Part4
import Order67ThirteenHighElevenLowWord43Part5
import Order67ThirteenHighElevenLowWord43Part6
import Order67ThirteenHighElevenLowWord43Part7

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph43_all_masks {m : Nat} (hm : m < 8192) :
    lowMaskOK graph43 m = true ∧ rowsCover graph43 m = true := by
  have blocks (i : Nat) (hi : i < 64) :
      (List.range 128).all (fun j => lowMaskOK graph43 (128*i+j) &&
        rowsCover graph43 (128*i+j)) = true := by
    interval_cases i
    · exact graph43_block_0
    · exact graph43_block_1
    · exact graph43_block_2
    · exact graph43_block_3
    · exact graph43_block_4
    · exact graph43_block_5
    · exact graph43_block_6
    · exact graph43_block_7
    · exact graph43_block_8
    · exact graph43_block_9
    · exact graph43_block_10
    · exact graph43_block_11
    · exact graph43_block_12
    · exact graph43_block_13
    · exact graph43_block_14
    · exact graph43_block_15
    · exact graph43_block_16
    · exact graph43_block_17
    · exact graph43_block_18
    · exact graph43_block_19
    · exact graph43_block_20
    · exact graph43_block_21
    · exact graph43_block_22
    · exact graph43_block_23
    · exact graph43_block_24
    · exact graph43_block_25
    · exact graph43_block_26
    · exact graph43_block_27
    · exact graph43_block_28
    · exact graph43_block_29
    · exact graph43_block_30
    · exact graph43_block_31
    · exact graph43_block_32
    · exact graph43_block_33
    · exact graph43_block_34
    · exact graph43_block_35
    · exact graph43_block_36
    · exact graph43_block_37
    · exact graph43_block_38
    · exact graph43_block_39
    · exact graph43_block_40
    · exact graph43_block_41
    · exact graph43_block_42
    · exact graph43_block_43
    · exact graph43_block_44
    · exact graph43_block_45
    · exact graph43_block_46
    · exact graph43_block_47
    · exact graph43_block_48
    · exact graph43_block_49
    · exact graph43_block_50
    · exact graph43_block_51
    · exact graph43_block_52
    · exact graph43_block_53
    · exact graph43_block_54
    · exact graph43_block_55
    · exact graph43_block_56
    · exact graph43_block_57
    · exact graph43_block_58
    · exact graph43_block_59
    · exact graph43_block_60
    · exact graph43_block_61
    · exact graph43_block_62
    · exact graph43_block_63

  have h := List.all_eq_true.mp (blocks (m/128) (by omega)) (m%128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(m/128)+m%128 = m := by omega
  simpa only [he,Bool.and_eq_true_iff] using h

#print axioms graph43_all_masks
end Erdos151.Order67.RankElevenLowWord
