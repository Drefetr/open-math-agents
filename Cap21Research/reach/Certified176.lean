import Batch176_0
import Batch176_1
import Batch176_2
import Batch176_3
import Batch176_4
import Batch176_5
import Batch176_6
import Batch176_7
import Batch176_8
import Batch176_9
import Batch176_10
import Batch176_11
import Batch176_12
import Batch176_13
import Batch176_14
import Batch176_15
import Batch176_16
import Batch176_17
import Batch176_18
import Batch176_19
import Batch176_20
import Batch176_21
import Batch176_22
import Batch176_23
import Batch176_24
import Batch176_25
import Batch176_26
import Batch176_27
import Batch176_28
import Batch176_29
import ReachSelector176

namespace Erdos151.Cap21.Reach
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
              split
              ·
                exact ⟨Replay.inputs,valid45⟩
              ·
                exact ⟨Replay.inputs,valid46⟩
            ·
              exact ⟨Replay.inputs,valid47⟩
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid48⟩
              ·
                exact ⟨Replay.inputs,valid49⟩
            ·
              exact ⟨Replay.inputs,valid50⟩
        ·
          split
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid51⟩
              ·
                exact ⟨Replay.inputs,valid52⟩
            ·
              exact ⟨Replay.inputs,valid53⟩
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid54⟩
              ·
                exact ⟨Replay.inputs,valid55⟩
            ·
              exact ⟨Replay.inputs,valid56⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid57⟩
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
              exact ⟨Replay.inputs,valid62⟩
        ·
          split
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid63⟩
              ·
                exact ⟨Replay.inputs,valid64⟩
            ·
              exact ⟨Replay.inputs,valid65⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid66⟩
            ·
              exact ⟨Replay.inputs,valid67⟩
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
                exact ⟨Replay.inputs,valid68⟩
              ·
                exact ⟨Replay.inputs,valid69⟩
            ·
              exact ⟨Replay.inputs,valid70⟩
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid71⟩
              ·
                exact ⟨Replay.inputs,valid72⟩
            ·
              exact ⟨Replay.inputs,valid73⟩
        ·
          split
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid74⟩
              ·
                exact ⟨Replay.inputs,valid75⟩
            ·
              exact ⟨Replay.inputs,valid76⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid77⟩
            ·
              exact ⟨Replay.inputs,valid78⟩
      ·
        split
        ·
          split
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid79⟩
              ·
                exact ⟨Replay.inputs,valid80⟩
            ·
              exact ⟨Replay.inputs,valid81⟩
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid82⟩
              ·
                exact ⟨Replay.inputs,valid83⟩
            ·
              exact ⟨Replay.inputs,valid84⟩
        ·
          split
          ·
            split
            ·
              split
              ·
                exact ⟨Replay.inputs,valid85⟩
              ·
                exact ⟨Replay.inputs,valid86⟩
            ·
              exact ⟨Replay.inputs,valid87⟩
          ·
            split
            ·
              exact ⟨Replay.inputs,valid88⟩
            ·
              exact ⟨Replay.inputs,valid89⟩
#print axioms certified

end Erdos151.Cap21.Reach
