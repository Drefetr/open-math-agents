import Batch175_0
import Batch175_1
import Batch175_2
import Batch175_3
import Batch175_4
import Batch175_5
import Batch175_6
import Batch175_7
import Batch175_8
import Batch175_9
import Batch175_10
import Batch175_11
import Batch175_12
import Batch175_13
import Batch175_14
import PrioritySelector175

namespace Erdos151.Cap21.Priority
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
            exact ⟨Replay.inputs,valid2⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid3⟩
            ·
              exact ⟨Replay.inputs,valid4⟩
          ·
            exact ⟨Replay.inputs,valid5⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid6⟩
            ·
              exact ⟨Replay.inputs,valid7⟩
          ·
            exact ⟨Replay.inputs,valid8⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid9⟩
            ·
              exact ⟨Replay.inputs,valid10⟩
          ·
            exact ⟨Replay.inputs,valid11⟩
    ·
      split
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid12⟩
            ·
              exact ⟨Replay.inputs,valid13⟩
          ·
            exact ⟨Replay.inputs,valid14⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid15⟩
            ·
              exact ⟨Replay.inputs,valid16⟩
          ·
            exact ⟨Replay.inputs,valid17⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid18⟩
            ·
              exact ⟨Replay.inputs,valid19⟩
          ·
            exact ⟨Replay.inputs,valid20⟩
        ·
          split
          ·
            exact ⟨Replay.inputs,valid21⟩
          ·
            exact ⟨Replay.inputs,valid22⟩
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
              exact ⟨Replay.inputs,valid23⟩
            ·
              exact ⟨Replay.inputs,valid24⟩
          ·
            exact ⟨Replay.inputs,valid25⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid26⟩
            ·
              exact ⟨Replay.inputs,valid27⟩
          ·
            exact ⟨Replay.inputs,valid28⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid29⟩
            ·
              exact ⟨Replay.inputs,valid30⟩
          ·
            exact ⟨Replay.inputs,valid31⟩
        ·
          split
          ·
            exact ⟨Replay.inputs,valid32⟩
          ·
            exact ⟨Replay.inputs,valid33⟩
    ·
      split
      ·
        split
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid34⟩
            ·
              exact ⟨Replay.inputs,valid35⟩
          ·
            exact ⟨Replay.inputs,valid36⟩
        ·
          split
          ·
            split
            ·
              exact ⟨Replay.inputs,valid37⟩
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
            exact ⟨Replay.inputs,valid42⟩
        ·
          split
          ·
            exact ⟨Replay.inputs,valid43⟩
          ·
            exact ⟨Replay.inputs,valid44⟩
#print axioms certified

end Erdos151.Cap21.Priority
