import Dir179_1
import Dir179_2
import Dir179_3
import Dir179_4
import Dir179_5
import Dir179_6
import Dir179_7
import Dir179_8
import Dir179_9
import Dir179_10
import Dir179_11
import Dir179_12
import Dir179_13
import Dir179_14
import Dir179_15
import Dir179_16
import Dir179_17
import Dir179_18
import Dir179_19
import Dir179_20
import Dir179_21
import Dir179_22
import Dir179_23
import Dir179_24
import Dir179_25
import Dir179_26
import Dir179_27
import Dir179_28
import Dir179_29
import Dir179_30
import Dir179_31
import Dir179_32
import Dir179_33
import Dir179_34
import Dir179_35
import Dir179_36
import Dir179_37
import Dir179_38
import Dir179_39
import Dir179_40
import Dir179_41
import Dir179_42
import Dir179_43
import Dir179_44
import Dir179_45
import Dir179_46
import Dir179_47
import Dir179_48
import Dir179_49
import Dir179_50
import Dir179_51
import Dir179_52

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid : ValidSelect select := by
  intro j
  unfold select
  split
  ·
    split
    ·
      split
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid1⟩
            ·
              exact ⟨inputs,valid2⟩
          ·
            split
            ·
              exact ⟨inputs,valid3⟩
            ·
              exact ⟨inputs,valid4⟩
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid5⟩
            ·
              exact ⟨inputs,valid6⟩
          ·
            exact ⟨inputs,valid7⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid8⟩
            ·
              exact ⟨inputs,valid9⟩
          ·
            exact ⟨inputs,valid10⟩
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid11⟩
            ·
              exact ⟨inputs,valid12⟩
          ·
            exact ⟨inputs,valid13⟩
    ·
      split
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid14⟩
            ·
              exact ⟨inputs,valid15⟩
          ·
            split
            ·
              exact ⟨inputs,valid16⟩
            ·
              exact ⟨inputs,valid17⟩
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid18⟩
            ·
              exact ⟨inputs,valid19⟩
          ·
            exact ⟨inputs,valid20⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid21⟩
            ·
              exact ⟨inputs,valid22⟩
          ·
            exact ⟨inputs,valid23⟩
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid24⟩
            ·
              exact ⟨inputs,valid25⟩
          ·
            exact ⟨inputs,valid26⟩
  ·
    split
    ·
      split
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid27⟩
            ·
              exact ⟨inputs,valid28⟩
          ·
            split
            ·
              exact ⟨inputs,valid29⟩
            ·
              exact ⟨inputs,valid30⟩
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid31⟩
            ·
              exact ⟨inputs,valid32⟩
          ·
            exact ⟨inputs,valid33⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid34⟩
            ·
              exact ⟨inputs,valid35⟩
          ·
            exact ⟨inputs,valid36⟩
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid37⟩
            ·
              exact ⟨inputs,valid38⟩
          ·
            exact ⟨inputs,valid39⟩
    ·
      split
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid40⟩
            ·
              exact ⟨inputs,valid41⟩
          ·
            split
            ·
              exact ⟨inputs,valid42⟩
            ·
              exact ⟨inputs,valid43⟩
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid44⟩
            ·
              exact ⟨inputs,valid45⟩
          ·
            exact ⟨inputs,valid46⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid47⟩
            ·
              exact ⟨inputs,valid48⟩
          ·
            exact ⟨inputs,valid49⟩
        ·
          split
          ·
            split
            ·
              exact ⟨inputs,valid50⟩
            ·
              exact ⟨inputs,valid51⟩
          ·
            exact ⟨inputs,valid52⟩
#print axioms valid

end Erdos151.Cap21.Replay
