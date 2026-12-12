import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.IntervalCases
import Order67ThirteenHighElevenLowWord101Block00
import Order67ThirteenHighElevenLowWord101Block01
import Order67ThirteenHighElevenLowWord101Block02
import Order67ThirteenHighElevenLowWord101Block03
import Order67ThirteenHighElevenLowWord101Block04
import Order67ThirteenHighElevenLowWord101Block05
import Order67ThirteenHighElevenLowWord101Block06
import Order67ThirteenHighElevenLowWord101Block07
import Order67ThirteenHighElevenLowWord101Block08
import Order67ThirteenHighElevenLowWord101Block09
import Order67ThirteenHighElevenLowWord101Block10
import Order67ThirteenHighElevenLowWord101Block11
import Order67ThirteenHighElevenLowWord101Block12
import Order67ThirteenHighElevenLowWord101Block13
import Order67ThirteenHighElevenLowWord101Block14
import Order67ThirteenHighElevenLowWord101Block15
import Order67ThirteenHighElevenLowWord101Block16
import Order67ThirteenHighElevenLowWord101Block17
import Order67ThirteenHighElevenLowWord101Block18
import Order67ThirteenHighElevenLowWord101Block19
import Order67ThirteenHighElevenLowWord101Block20
import Order67ThirteenHighElevenLowWord101Block21
import Order67ThirteenHighElevenLowWord101Block22
import Order67ThirteenHighElevenLowWord101Block23
import Order67ThirteenHighElevenLowWord101Block24
import Order67ThirteenHighElevenLowWord101Block25
import Order67ThirteenHighElevenLowWord101Block26
import Order67ThirteenHighElevenLowWord101Block27
import Order67ThirteenHighElevenLowWord101Block28
import Order67ThirteenHighElevenLowWord101Block29
import Order67ThirteenHighElevenLowWord101Block30
import Order67ThirteenHighElevenLowWord101Block31
import Order67ThirteenHighElevenLowWord101Block32
import Order67ThirteenHighElevenLowWord101Block33
import Order67ThirteenHighElevenLowWord101Block34
import Order67ThirteenHighElevenLowWord101Block35
import Order67ThirteenHighElevenLowWord101Block36
import Order67ThirteenHighElevenLowWord101Block37
import Order67ThirteenHighElevenLowWord101Block38
import Order67ThirteenHighElevenLowWord101Block39
import Order67ThirteenHighElevenLowWord101Block40
import Order67ThirteenHighElevenLowWord101Block41
import Order67ThirteenHighElevenLowWord101Block42
import Order67ThirteenHighElevenLowWord101Block43
import Order67ThirteenHighElevenLowWord101Block44
import Order67ThirteenHighElevenLowWord101Block45
import Order67ThirteenHighElevenLowWord101Block46
import Order67ThirteenHighElevenLowWord101Block47
import Order67ThirteenHighElevenLowWord101Block48
import Order67ThirteenHighElevenLowWord101Block49
import Order67ThirteenHighElevenLowWord101Block50
import Order67ThirteenHighElevenLowWord101Block51
import Order67ThirteenHighElevenLowWord101Block52
import Order67ThirteenHighElevenLowWord101Block53
import Order67ThirteenHighElevenLowWord101Block54
import Order67ThirteenHighElevenLowWord101Block55
import Order67ThirteenHighElevenLowWord101Block56
import Order67ThirteenHighElevenLowWord101Block57
import Order67ThirteenHighElevenLowWord101Block58
import Order67ThirteenHighElevenLowWord101Block59
import Order67ThirteenHighElevenLowWord101Block60
import Order67ThirteenHighElevenLowWord101Block61
import Order67ThirteenHighElevenLowWord101Block62
import Order67ThirteenHighElevenLowWord101Block63


namespace Erdos151.Order67.RankElevenLowWord

theorem graph101_all_masks {m : Nat} (hm : m < 8192) :
    lowMaskOK graph101 m = true ∧ rowsCover graph101 m = true := by
  have blocks (i : Nat) (hi : i < 64) :
      (List.range 128).all (fun j => lowMaskOK graph101 (128*i+j) &&
        rowsCover graph101 (128*i+j)) = true := by
    interval_cases i
    · exact graph101_block_0
    · exact graph101_block_1
    · exact graph101_block_2
    · exact graph101_block_3
    · exact graph101_block_4
    · exact graph101_block_5
    · exact graph101_block_6
    · exact graph101_block_7
    · exact graph101_block_8
    · exact graph101_block_9
    · exact graph101_block_10
    · exact graph101_block_11
    · exact graph101_block_12
    · exact graph101_block_13
    · exact graph101_block_14
    · exact graph101_block_15
    · exact graph101_block_16
    · exact graph101_block_17
    · exact graph101_block_18
    · exact graph101_block_19
    · exact graph101_block_20
    · exact graph101_block_21
    · exact graph101_block_22
    · exact graph101_block_23
    · exact graph101_block_24
    · exact graph101_block_25
    · exact graph101_block_26
    · exact graph101_block_27
    · exact graph101_block_28
    · exact graph101_block_29
    · exact graph101_block_30
    · exact graph101_block_31
    · exact graph101_block_32
    · exact graph101_block_33
    · exact graph101_block_34
    · exact graph101_block_35
    · exact graph101_block_36
    · exact graph101_block_37
    · exact graph101_block_38
    · exact graph101_block_39
    · exact graph101_block_40
    · exact graph101_block_41
    · exact graph101_block_42
    · exact graph101_block_43
    · exact graph101_block_44
    · exact graph101_block_45
    · exact graph101_block_46
    · exact graph101_block_47
    · exact graph101_block_48
    · exact graph101_block_49
    · exact graph101_block_50
    · exact graph101_block_51
    · exact graph101_block_52
    · exact graph101_block_53
    · exact graph101_block_54
    · exact graph101_block_55
    · exact graph101_block_56
    · exact graph101_block_57
    · exact graph101_block_58
    · exact graph101_block_59
    · exact graph101_block_60
    · exact graph101_block_61
    · exact graph101_block_62
    · exact graph101_block_63

  have h := List.all_eq_true.mp (blocks (m/128) (by omega)) (m%128)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : 128*(m/128)+m%128 = m := by omega
  simpa only [he,Bool.and_eq_true_iff] using h

#print axioms graph101_all_masks
end Erdos151.Order67.RankElevenLowWord
