import Batch178_0
import Batch178_1
import Batch178_2
import Batch178_3
import Batch178_4
import Batch178_5
import Batch178_6
import Batch178_7
import Batch178_8
import Batch178_9
import Batch178_10
import Batch178_11
import Batch178_12
import Batch178_13
import Batch178_14
import Batch178_15
import PairSelector178

namespace Erdos151.Cap21.Paired
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem certified : Certified choose := by
  intro j
  unfold choose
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
              exact ⟨Replay.inputs,valid0⟩
            ·
              exact ⟨Replay.inputs,valid1⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid2⟩
            ·
              exact ⟨Replay.inputs,valid3⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid4⟩
            ·
              exact ⟨Replay.inputs,valid5⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid6⟩
            ·
              exact ⟨Replay.inputs,valid7⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid8⟩
            ·
              exact ⟨Replay.inputs,valid9⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid10⟩
            ·
              exact ⟨Replay.inputs,valid11⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid12⟩
            ·
              exact ⟨Replay.inputs,valid13⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid14⟩
            ·
              exact ⟨Replay.inputs,valid15⟩
    ·
      split
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid16⟩
            ·
              exact ⟨Replay.inputs,valid17⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid18⟩
            ·
              exact ⟨Replay.inputs,valid19⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid20⟩
            ·
              exact ⟨Replay.inputs,valid21⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid22⟩
            ·
              exact ⟨Replay.inputs,valid23⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid24⟩
            ·
              exact ⟨Replay.inputs,valid25⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid26⟩
            ·
              exact ⟨Replay.inputs,valid27⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid28⟩
            ·
              exact ⟨Replay.inputs,valid29⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid30⟩
            ·
              exact ⟨Replay.inputs,valid31⟩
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
              exact ⟨Replay.inputs,valid32⟩
            ·
              exact ⟨Replay.inputs,valid33⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid34⟩
            ·
              exact ⟨Replay.inputs,valid35⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid36⟩
            ·
              exact ⟨Replay.inputs,valid37⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid38⟩
            ·
              exact ⟨Replay.inputs,valid39⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid40⟩
            ·
              exact ⟨Replay.inputs,valid41⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid42⟩
            ·
              exact ⟨Replay.inputs,valid43⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid44⟩
            ·
              exact ⟨Replay.inputs,valid45⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid46⟩
            ·
              exact ⟨Replay.inputs,valid47⟩
    ·
      split
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid48⟩
            ·
              exact ⟨Replay.inputs,valid49⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid50⟩
            ·
              exact ⟨Replay.inputs,valid51⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid52⟩
            ·
              exact ⟨Replay.inputs,valid53⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid54⟩
            ·
              exact ⟨Replay.inputs,valid55⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid56⟩
            ·
              exact ⟨Replay.inputs,valid57⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid58⟩
            ·
              exact ⟨Replay.inputs,valid59⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid60⟩
            ·
              exact ⟨Replay.inputs,valid61⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid62⟩
            ·
              exact ⟨Replay.inputs,valid63⟩
#print axioms certified

end Erdos151.Cap21.Paired
