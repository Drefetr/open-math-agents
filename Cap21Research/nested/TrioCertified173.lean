import TrioBatch173_0
import TrioBatch173_1
import TrioBatch173_2
import TrioBatch173_3
import TrioBatch173_4
import TrioBatch173_5
import TrioBatch173_6
import TrioBatch173_7
import TrioBatch173_8
import TrioBatch173_9
import TrioBatch173_10
import TrioBatch173_11
import TrioBatch173_12
import TrioBatch173_13
import TrioBatch173_14
import TrioBatch173_15
import TrioBatch173_16
import TrioBatch173_17
import TrioBatch173_18
import TrioBatch173_19
import TrioBatch173_20
import TrioBatch173_21
import TrioBatch173_22
import TrioBatch173_23
import TrioBatch173_24
import TrioBatch173_25
import TrioBatch173_26
import TrioBatch173_27
import TrioBatch173_28
import TrioBatch173_29
import TrioBatch173_30
import TrioBatch173_31
import TrioBatch173_32
import TrioBatch173_33
import TrioBatch173_34
import TrioBatch173_35
import TrioBatch173_36
import TrioBatch173_37
import TrioBatch173_38
import TrioBatch173_39
import TrioBatch173_40
import TrioBatch173_41
import TrioBatch173_42
import TrioBatch173_43
import TrioBatch173_44
import TrioBatch173_45
import TrioBatch173_46
import TrioBatch173_47
import TrioBatch173_48
import TrioBatch173_49
import TrioBatch173_50
import TrioBatch173_51
import TrioBatch173_52
import TrioSelector173

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem bothValid (P : Prop) [Decidable P] {a b : Table}
    (ha : ∃ d p, a.Valid d p) (hb : ∃ d p, b.Valid d p) :
    ∃ d p, (if P then a else b).Valid d p := by
  split <;> assumption

theorem certified : Certified choose := by
  intro j
  unfold choose
  refine bothValid (j ≤ 151) ?_ ?_
  ·
    refine bothValid (j ≤ 75) ?_ ?_
    ·
      refine bothValid (j ≤ 37) ?_ ?_
      ·
        refine bothValid (j ≤ 18) ?_ ?_
        ·
          refine bothValid (j ≤ 9) ?_ ?_
          ·
            refine bothValid (j ≤ 4) ?_ ?_
            ·
              refine bothValid (j ≤ 2) ?_ ?_
              ·
                refine bothValid (j ≤ 1) ?_ ?_
                ·
                  refine bothValid (j ≤ 0) ?_ ?_
                  ·
                    exact ⟨_,_,valid0⟩
                  ·
                    exact ⟨_,_,valid1⟩
                ·
                  exact ⟨_,_,valid2⟩
              ·
                refine bothValid (j ≤ 3) ?_ ?_
                ·
                  exact ⟨_,_,valid3⟩
                ·
                  exact ⟨_,_,valid4⟩
            ·
              refine bothValid (j ≤ 7) ?_ ?_
              ·
                refine bothValid (j ≤ 6) ?_ ?_
                ·
                  refine bothValid (j ≤ 5) ?_ ?_
                  ·
                    exact ⟨_,_,valid5⟩
                  ·
                    exact ⟨_,_,valid6⟩
                ·
                  exact ⟨_,_,valid7⟩
              ·
                refine bothValid (j ≤ 8) ?_ ?_
                ·
                  exact ⟨_,_,valid8⟩
                ·
                  exact ⟨_,_,valid9⟩
          ·
            refine bothValid (j ≤ 14) ?_ ?_
            ·
              refine bothValid (j ≤ 12) ?_ ?_
              ·
                refine bothValid (j ≤ 11) ?_ ?_
                ·
                  refine bothValid (j ≤ 10) ?_ ?_
                  ·
                    exact ⟨_,_,valid10⟩
                  ·
                    exact ⟨_,_,valid11⟩
                ·
                  exact ⟨_,_,valid12⟩
              ·
                refine bothValid (j ≤ 13) ?_ ?_
                ·
                  exact ⟨_,_,valid13⟩
                ·
                  exact ⟨_,_,valid14⟩
            ·
              refine bothValid (j ≤ 16) ?_ ?_
              ·
                refine bothValid (j ≤ 15) ?_ ?_
                ·
                  exact ⟨_,_,valid15⟩
                ·
                  exact ⟨_,_,valid16⟩
              ·
                refine bothValid (j ≤ 17) ?_ ?_
                ·
                  exact ⟨_,_,valid17⟩
                ·
                  exact ⟨_,_,valid18⟩
        ·
          refine bothValid (j ≤ 28) ?_ ?_
          ·
            refine bothValid (j ≤ 23) ?_ ?_
            ·
              refine bothValid (j ≤ 21) ?_ ?_
              ·
                refine bothValid (j ≤ 20) ?_ ?_
                ·
                  refine bothValid (j ≤ 19) ?_ ?_
                  ·
                    exact ⟨_,_,valid19⟩
                  ·
                    exact ⟨_,_,valid20⟩
                ·
                  exact ⟨_,_,valid21⟩
              ·
                refine bothValid (j ≤ 22) ?_ ?_
                ·
                  exact ⟨_,_,valid22⟩
                ·
                  exact ⟨_,_,valid23⟩
            ·
              refine bothValid (j ≤ 26) ?_ ?_
              ·
                refine bothValid (j ≤ 25) ?_ ?_
                ·
                  refine bothValid (j ≤ 24) ?_ ?_
                  ·
                    exact ⟨_,_,valid24⟩
                  ·
                    exact ⟨_,_,valid25⟩
                ·
                  exact ⟨_,_,valid26⟩
              ·
                refine bothValid (j ≤ 27) ?_ ?_
                ·
                  exact ⟨_,_,valid27⟩
                ·
                  exact ⟨_,_,valid28⟩
          ·
            refine bothValid (j ≤ 33) ?_ ?_
            ·
              refine bothValid (j ≤ 31) ?_ ?_
              ·
                refine bothValid (j ≤ 30) ?_ ?_
                ·
                  refine bothValid (j ≤ 29) ?_ ?_
                  ·
                    exact ⟨_,_,valid29⟩
                  ·
                    exact ⟨_,_,valid30⟩
                ·
                  exact ⟨_,_,valid31⟩
              ·
                refine bothValid (j ≤ 32) ?_ ?_
                ·
                  exact ⟨_,_,valid32⟩
                ·
                  exact ⟨_,_,valid33⟩
            ·
              refine bothValid (j ≤ 35) ?_ ?_
              ·
                refine bothValid (j ≤ 34) ?_ ?_
                ·
                  exact ⟨_,_,valid34⟩
                ·
                  exact ⟨_,_,valid35⟩
              ·
                refine bothValid (j ≤ 36) ?_ ?_
                ·
                  exact ⟨_,_,valid36⟩
                ·
                  exact ⟨_,_,valid37⟩
      ·
        refine bothValid (j ≤ 56) ?_ ?_
        ·
          refine bothValid (j ≤ 47) ?_ ?_
          ·
            refine bothValid (j ≤ 42) ?_ ?_
            ·
              refine bothValid (j ≤ 40) ?_ ?_
              ·
                refine bothValid (j ≤ 39) ?_ ?_
                ·
                  refine bothValid (j ≤ 38) ?_ ?_
                  ·
                    exact ⟨_,_,valid38⟩
                  ·
                    exact ⟨_,_,valid39⟩
                ·
                  exact ⟨_,_,valid40⟩
              ·
                refine bothValid (j ≤ 41) ?_ ?_
                ·
                  exact ⟨_,_,valid41⟩
                ·
                  exact ⟨_,_,valid42⟩
            ·
              refine bothValid (j ≤ 45) ?_ ?_
              ·
                refine bothValid (j ≤ 44) ?_ ?_
                ·
                  refine bothValid (j ≤ 43) ?_ ?_
                  ·
                    exact ⟨_,_,valid43⟩
                  ·
                    exact ⟨_,_,valid44⟩
                ·
                  exact ⟨_,_,valid45⟩
              ·
                refine bothValid (j ≤ 46) ?_ ?_
                ·
                  exact ⟨_,_,valid46⟩
                ·
                  exact ⟨_,_,valid47⟩
          ·
            refine bothValid (j ≤ 52) ?_ ?_
            ·
              refine bothValid (j ≤ 50) ?_ ?_
              ·
                refine bothValid (j ≤ 49) ?_ ?_
                ·
                  refine bothValid (j ≤ 48) ?_ ?_
                  ·
                    exact ⟨_,_,valid48⟩
                  ·
                    exact ⟨_,_,valid49⟩
                ·
                  exact ⟨_,_,valid50⟩
              ·
                refine bothValid (j ≤ 51) ?_ ?_
                ·
                  exact ⟨_,_,valid51⟩
                ·
                  exact ⟨_,_,valid52⟩
            ·
              refine bothValid (j ≤ 54) ?_ ?_
              ·
                refine bothValid (j ≤ 53) ?_ ?_
                ·
                  exact ⟨_,_,valid53⟩
                ·
                  exact ⟨_,_,valid54⟩
              ·
                refine bothValid (j ≤ 55) ?_ ?_
                ·
                  exact ⟨_,_,valid55⟩
                ·
                  exact ⟨_,_,valid56⟩
        ·
          refine bothValid (j ≤ 66) ?_ ?_
          ·
            refine bothValid (j ≤ 61) ?_ ?_
            ·
              refine bothValid (j ≤ 59) ?_ ?_
              ·
                refine bothValid (j ≤ 58) ?_ ?_
                ·
                  refine bothValid (j ≤ 57) ?_ ?_
                  ·
                    exact ⟨_,_,valid57⟩
                  ·
                    exact ⟨_,_,valid58⟩
                ·
                  exact ⟨_,_,valid59⟩
              ·
                refine bothValid (j ≤ 60) ?_ ?_
                ·
                  exact ⟨_,_,valid60⟩
                ·
                  exact ⟨_,_,valid61⟩
            ·
              refine bothValid (j ≤ 64) ?_ ?_
              ·
                refine bothValid (j ≤ 63) ?_ ?_
                ·
                  refine bothValid (j ≤ 62) ?_ ?_
                  ·
                    exact ⟨_,_,valid62⟩
                  ·
                    exact ⟨_,_,valid63⟩
                ·
                  exact ⟨_,_,valid64⟩
              ·
                refine bothValid (j ≤ 65) ?_ ?_
                ·
                  exact ⟨_,_,valid65⟩
                ·
                  exact ⟨_,_,valid66⟩
          ·
            refine bothValid (j ≤ 71) ?_ ?_
            ·
              refine bothValid (j ≤ 69) ?_ ?_
              ·
                refine bothValid (j ≤ 68) ?_ ?_
                ·
                  refine bothValid (j ≤ 67) ?_ ?_
                  ·
                    exact ⟨_,_,valid67⟩
                  ·
                    exact ⟨_,_,valid68⟩
                ·
                  exact ⟨_,_,valid69⟩
              ·
                refine bothValid (j ≤ 70) ?_ ?_
                ·
                  exact ⟨_,_,valid70⟩
                ·
                  exact ⟨_,_,valid71⟩
            ·
              refine bothValid (j ≤ 73) ?_ ?_
              ·
                refine bothValid (j ≤ 72) ?_ ?_
                ·
                  exact ⟨_,_,valid72⟩
                ·
                  exact ⟨_,_,valid73⟩
              ·
                refine bothValid (j ≤ 74) ?_ ?_
                ·
                  exact ⟨_,_,valid74⟩
                ·
                  exact ⟨_,_,valid75⟩
    ·
      refine bothValid (j ≤ 113) ?_ ?_
      ·
        refine bothValid (j ≤ 94) ?_ ?_
        ·
          refine bothValid (j ≤ 85) ?_ ?_
          ·
            refine bothValid (j ≤ 80) ?_ ?_
            ·
              refine bothValid (j ≤ 78) ?_ ?_
              ·
                refine bothValid (j ≤ 77) ?_ ?_
                ·
                  refine bothValid (j ≤ 76) ?_ ?_
                  ·
                    exact ⟨_,_,valid76⟩
                  ·
                    exact ⟨_,_,valid77⟩
                ·
                  exact ⟨_,_,valid78⟩
              ·
                refine bothValid (j ≤ 79) ?_ ?_
                ·
                  exact ⟨_,_,valid79⟩
                ·
                  exact ⟨_,_,valid80⟩
            ·
              refine bothValid (j ≤ 83) ?_ ?_
              ·
                refine bothValid (j ≤ 82) ?_ ?_
                ·
                  refine bothValid (j ≤ 81) ?_ ?_
                  ·
                    exact ⟨_,_,valid81⟩
                  ·
                    exact ⟨_,_,valid82⟩
                ·
                  exact ⟨_,_,valid83⟩
              ·
                refine bothValid (j ≤ 84) ?_ ?_
                ·
                  exact ⟨_,_,valid84⟩
                ·
                  exact ⟨_,_,valid85⟩
          ·
            refine bothValid (j ≤ 90) ?_ ?_
            ·
              refine bothValid (j ≤ 88) ?_ ?_
              ·
                refine bothValid (j ≤ 87) ?_ ?_
                ·
                  refine bothValid (j ≤ 86) ?_ ?_
                  ·
                    exact ⟨_,_,valid86⟩
                  ·
                    exact ⟨_,_,valid87⟩
                ·
                  exact ⟨_,_,valid88⟩
              ·
                refine bothValid (j ≤ 89) ?_ ?_
                ·
                  exact ⟨_,_,valid89⟩
                ·
                  exact ⟨_,_,valid90⟩
            ·
              refine bothValid (j ≤ 92) ?_ ?_
              ·
                refine bothValid (j ≤ 91) ?_ ?_
                ·
                  exact ⟨_,_,valid91⟩
                ·
                  exact ⟨_,_,valid92⟩
              ·
                refine bothValid (j ≤ 93) ?_ ?_
                ·
                  exact ⟨_,_,valid93⟩
                ·
                  exact ⟨_,_,valid94⟩
        ·
          refine bothValid (j ≤ 104) ?_ ?_
          ·
            refine bothValid (j ≤ 99) ?_ ?_
            ·
              refine bothValid (j ≤ 97) ?_ ?_
              ·
                refine bothValid (j ≤ 96) ?_ ?_
                ·
                  refine bothValid (j ≤ 95) ?_ ?_
                  ·
                    exact ⟨_,_,valid95⟩
                  ·
                    exact ⟨_,_,valid96⟩
                ·
                  exact ⟨_,_,valid97⟩
              ·
                refine bothValid (j ≤ 98) ?_ ?_
                ·
                  exact ⟨_,_,valid98⟩
                ·
                  exact ⟨_,_,valid99⟩
            ·
              refine bothValid (j ≤ 102) ?_ ?_
              ·
                refine bothValid (j ≤ 101) ?_ ?_
                ·
                  refine bothValid (j ≤ 100) ?_ ?_
                  ·
                    exact ⟨_,_,valid100⟩
                  ·
                    exact ⟨_,_,valid101⟩
                ·
                  exact ⟨_,_,valid102⟩
              ·
                refine bothValid (j ≤ 103) ?_ ?_
                ·
                  exact ⟨_,_,valid103⟩
                ·
                  exact ⟨_,_,valid104⟩
          ·
            refine bothValid (j ≤ 109) ?_ ?_
            ·
              refine bothValid (j ≤ 107) ?_ ?_
              ·
                refine bothValid (j ≤ 106) ?_ ?_
                ·
                  refine bothValid (j ≤ 105) ?_ ?_
                  ·
                    exact ⟨_,_,valid105⟩
                  ·
                    exact ⟨_,_,valid106⟩
                ·
                  exact ⟨_,_,valid107⟩
              ·
                refine bothValid (j ≤ 108) ?_ ?_
                ·
                  exact ⟨_,_,valid108⟩
                ·
                  exact ⟨_,_,valid109⟩
            ·
              refine bothValid (j ≤ 111) ?_ ?_
              ·
                refine bothValid (j ≤ 110) ?_ ?_
                ·
                  exact ⟨_,_,valid110⟩
                ·
                  exact ⟨_,_,valid111⟩
              ·
                refine bothValid (j ≤ 112) ?_ ?_
                ·
                  exact ⟨_,_,valid112⟩
                ·
                  exact ⟨_,_,valid113⟩
      ·
        refine bothValid (j ≤ 132) ?_ ?_
        ·
          refine bothValid (j ≤ 123) ?_ ?_
          ·
            refine bothValid (j ≤ 118) ?_ ?_
            ·
              refine bothValid (j ≤ 116) ?_ ?_
              ·
                refine bothValid (j ≤ 115) ?_ ?_
                ·
                  refine bothValid (j ≤ 114) ?_ ?_
                  ·
                    exact ⟨_,_,valid114⟩
                  ·
                    exact ⟨_,_,valid115⟩
                ·
                  exact ⟨_,_,valid116⟩
              ·
                refine bothValid (j ≤ 117) ?_ ?_
                ·
                  exact ⟨_,_,valid117⟩
                ·
                  exact ⟨_,_,valid118⟩
            ·
              refine bothValid (j ≤ 121) ?_ ?_
              ·
                refine bothValid (j ≤ 120) ?_ ?_
                ·
                  refine bothValid (j ≤ 119) ?_ ?_
                  ·
                    exact ⟨_,_,valid119⟩
                  ·
                    exact ⟨_,_,valid120⟩
                ·
                  exact ⟨_,_,valid121⟩
              ·
                refine bothValid (j ≤ 122) ?_ ?_
                ·
                  exact ⟨_,_,valid122⟩
                ·
                  exact ⟨_,_,valid123⟩
          ·
            refine bothValid (j ≤ 128) ?_ ?_
            ·
              refine bothValid (j ≤ 126) ?_ ?_
              ·
                refine bothValid (j ≤ 125) ?_ ?_
                ·
                  refine bothValid (j ≤ 124) ?_ ?_
                  ·
                    exact ⟨_,_,valid124⟩
                  ·
                    exact ⟨_,_,valid125⟩
                ·
                  exact ⟨_,_,valid126⟩
              ·
                refine bothValid (j ≤ 127) ?_ ?_
                ·
                  exact ⟨_,_,valid127⟩
                ·
                  exact ⟨_,_,valid128⟩
            ·
              refine bothValid (j ≤ 130) ?_ ?_
              ·
                refine bothValid (j ≤ 129) ?_ ?_
                ·
                  exact ⟨_,_,valid129⟩
                ·
                  exact ⟨_,_,valid130⟩
              ·
                refine bothValid (j ≤ 131) ?_ ?_
                ·
                  exact ⟨_,_,valid131⟩
                ·
                  exact ⟨_,_,valid132⟩
        ·
          refine bothValid (j ≤ 142) ?_ ?_
          ·
            refine bothValid (j ≤ 137) ?_ ?_
            ·
              refine bothValid (j ≤ 135) ?_ ?_
              ·
                refine bothValid (j ≤ 134) ?_ ?_
                ·
                  refine bothValid (j ≤ 133) ?_ ?_
                  ·
                    exact ⟨_,_,valid133⟩
                  ·
                    exact ⟨_,_,valid134⟩
                ·
                  exact ⟨_,_,valid135⟩
              ·
                refine bothValid (j ≤ 136) ?_ ?_
                ·
                  exact ⟨_,_,valid136⟩
                ·
                  exact ⟨_,_,valid137⟩
            ·
              refine bothValid (j ≤ 140) ?_ ?_
              ·
                refine bothValid (j ≤ 139) ?_ ?_
                ·
                  refine bothValid (j ≤ 138) ?_ ?_
                  ·
                    exact ⟨_,_,valid138⟩
                  ·
                    exact ⟨_,_,valid139⟩
                ·
                  exact ⟨_,_,valid140⟩
              ·
                refine bothValid (j ≤ 141) ?_ ?_
                ·
                  exact ⟨_,_,valid141⟩
                ·
                  exact ⟨_,_,valid142⟩
          ·
            refine bothValid (j ≤ 147) ?_ ?_
            ·
              refine bothValid (j ≤ 145) ?_ ?_
              ·
                refine bothValid (j ≤ 144) ?_ ?_
                ·
                  refine bothValid (j ≤ 143) ?_ ?_
                  ·
                    exact ⟨_,_,valid143⟩
                  ·
                    exact ⟨_,_,valid144⟩
                ·
                  exact ⟨_,_,valid145⟩
              ·
                refine bothValid (j ≤ 146) ?_ ?_
                ·
                  exact ⟨_,_,valid146⟩
                ·
                  exact ⟨_,_,valid147⟩
            ·
              refine bothValid (j ≤ 149) ?_ ?_
              ·
                refine bothValid (j ≤ 148) ?_ ?_
                ·
                  exact ⟨_,_,valid148⟩
                ·
                  exact ⟨_,_,valid149⟩
              ·
                refine bothValid (j ≤ 150) ?_ ?_
                ·
                  exact ⟨_,_,valid150⟩
                ·
                  exact ⟨_,_,valid151⟩
  ·
    refine bothValid (j ≤ 227) ?_ ?_
    ·
      refine bothValid (j ≤ 189) ?_ ?_
      ·
        refine bothValid (j ≤ 170) ?_ ?_
        ·
          refine bothValid (j ≤ 161) ?_ ?_
          ·
            refine bothValid (j ≤ 156) ?_ ?_
            ·
              refine bothValid (j ≤ 154) ?_ ?_
              ·
                refine bothValid (j ≤ 153) ?_ ?_
                ·
                  refine bothValid (j ≤ 152) ?_ ?_
                  ·
                    exact ⟨_,_,valid152⟩
                  ·
                    exact ⟨_,_,valid153⟩
                ·
                  exact ⟨_,_,valid154⟩
              ·
                refine bothValid (j ≤ 155) ?_ ?_
                ·
                  exact ⟨_,_,valid155⟩
                ·
                  exact ⟨_,_,valid156⟩
            ·
              refine bothValid (j ≤ 159) ?_ ?_
              ·
                refine bothValid (j ≤ 158) ?_ ?_
                ·
                  refine bothValid (j ≤ 157) ?_ ?_
                  ·
                    exact ⟨_,_,valid157⟩
                  ·
                    exact ⟨_,_,valid158⟩
                ·
                  exact ⟨_,_,valid159⟩
              ·
                refine bothValid (j ≤ 160) ?_ ?_
                ·
                  exact ⟨_,_,valid160⟩
                ·
                  exact ⟨_,_,valid161⟩
          ·
            refine bothValid (j ≤ 166) ?_ ?_
            ·
              refine bothValid (j ≤ 164) ?_ ?_
              ·
                refine bothValid (j ≤ 163) ?_ ?_
                ·
                  refine bothValid (j ≤ 162) ?_ ?_
                  ·
                    exact ⟨_,_,valid162⟩
                  ·
                    exact ⟨_,_,valid163⟩
                ·
                  exact ⟨_,_,valid164⟩
              ·
                refine bothValid (j ≤ 165) ?_ ?_
                ·
                  exact ⟨_,_,valid165⟩
                ·
                  exact ⟨_,_,valid166⟩
            ·
              refine bothValid (j ≤ 168) ?_ ?_
              ·
                refine bothValid (j ≤ 167) ?_ ?_
                ·
                  exact ⟨_,_,valid167⟩
                ·
                  exact ⟨_,_,valid168⟩
              ·
                refine bothValid (j ≤ 169) ?_ ?_
                ·
                  exact ⟨_,_,valid169⟩
                ·
                  exact ⟨_,_,valid170⟩
        ·
          refine bothValid (j ≤ 180) ?_ ?_
          ·
            refine bothValid (j ≤ 175) ?_ ?_
            ·
              refine bothValid (j ≤ 173) ?_ ?_
              ·
                refine bothValid (j ≤ 172) ?_ ?_
                ·
                  refine bothValid (j ≤ 171) ?_ ?_
                  ·
                    exact ⟨_,_,valid171⟩
                  ·
                    exact ⟨_,_,valid172⟩
                ·
                  exact ⟨_,_,valid173⟩
              ·
                refine bothValid (j ≤ 174) ?_ ?_
                ·
                  exact ⟨_,_,valid174⟩
                ·
                  exact ⟨_,_,valid175⟩
            ·
              refine bothValid (j ≤ 178) ?_ ?_
              ·
                refine bothValid (j ≤ 177) ?_ ?_
                ·
                  refine bothValid (j ≤ 176) ?_ ?_
                  ·
                    exact ⟨_,_,valid176⟩
                  ·
                    exact ⟨_,_,valid177⟩
                ·
                  exact ⟨_,_,valid178⟩
              ·
                refine bothValid (j ≤ 179) ?_ ?_
                ·
                  exact ⟨_,_,valid179⟩
                ·
                  exact ⟨_,_,valid180⟩
          ·
            refine bothValid (j ≤ 185) ?_ ?_
            ·
              refine bothValid (j ≤ 183) ?_ ?_
              ·
                refine bothValid (j ≤ 182) ?_ ?_
                ·
                  refine bothValid (j ≤ 181) ?_ ?_
                  ·
                    exact ⟨_,_,valid181⟩
                  ·
                    exact ⟨_,_,valid182⟩
                ·
                  exact ⟨_,_,valid183⟩
              ·
                refine bothValid (j ≤ 184) ?_ ?_
                ·
                  exact ⟨_,_,valid184⟩
                ·
                  exact ⟨_,_,valid185⟩
            ·
              refine bothValid (j ≤ 187) ?_ ?_
              ·
                refine bothValid (j ≤ 186) ?_ ?_
                ·
                  exact ⟨_,_,valid186⟩
                ·
                  exact ⟨_,_,valid187⟩
              ·
                refine bothValid (j ≤ 188) ?_ ?_
                ·
                  exact ⟨_,_,valid188⟩
                ·
                  exact ⟨_,_,valid189⟩
      ·
        refine bothValid (j ≤ 208) ?_ ?_
        ·
          refine bothValid (j ≤ 199) ?_ ?_
          ·
            refine bothValid (j ≤ 194) ?_ ?_
            ·
              refine bothValid (j ≤ 192) ?_ ?_
              ·
                refine bothValid (j ≤ 191) ?_ ?_
                ·
                  refine bothValid (j ≤ 190) ?_ ?_
                  ·
                    exact ⟨_,_,valid190⟩
                  ·
                    exact ⟨_,_,valid191⟩
                ·
                  exact ⟨_,_,valid192⟩
              ·
                refine bothValid (j ≤ 193) ?_ ?_
                ·
                  exact ⟨_,_,valid193⟩
                ·
                  exact ⟨_,_,valid194⟩
            ·
              refine bothValid (j ≤ 197) ?_ ?_
              ·
                refine bothValid (j ≤ 196) ?_ ?_
                ·
                  refine bothValid (j ≤ 195) ?_ ?_
                  ·
                    exact ⟨_,_,valid195⟩
                  ·
                    exact ⟨_,_,valid196⟩
                ·
                  exact ⟨_,_,valid197⟩
              ·
                refine bothValid (j ≤ 198) ?_ ?_
                ·
                  exact ⟨_,_,valid198⟩
                ·
                  exact ⟨_,_,valid199⟩
          ·
            refine bothValid (j ≤ 204) ?_ ?_
            ·
              refine bothValid (j ≤ 202) ?_ ?_
              ·
                refine bothValid (j ≤ 201) ?_ ?_
                ·
                  refine bothValid (j ≤ 200) ?_ ?_
                  ·
                    exact ⟨_,_,valid200⟩
                  ·
                    exact ⟨_,_,valid201⟩
                ·
                  exact ⟨_,_,valid202⟩
              ·
                refine bothValid (j ≤ 203) ?_ ?_
                ·
                  exact ⟨_,_,valid203⟩
                ·
                  exact ⟨_,_,valid204⟩
            ·
              refine bothValid (j ≤ 206) ?_ ?_
              ·
                refine bothValid (j ≤ 205) ?_ ?_
                ·
                  exact ⟨_,_,valid205⟩
                ·
                  exact ⟨_,_,valid206⟩
              ·
                refine bothValid (j ≤ 207) ?_ ?_
                ·
                  exact ⟨_,_,valid207⟩
                ·
                  exact ⟨_,_,valid208⟩
        ·
          refine bothValid (j ≤ 218) ?_ ?_
          ·
            refine bothValid (j ≤ 213) ?_ ?_
            ·
              refine bothValid (j ≤ 211) ?_ ?_
              ·
                refine bothValid (j ≤ 210) ?_ ?_
                ·
                  refine bothValid (j ≤ 209) ?_ ?_
                  ·
                    exact ⟨_,_,valid209⟩
                  ·
                    exact ⟨_,_,valid210⟩
                ·
                  exact ⟨_,_,valid211⟩
              ·
                refine bothValid (j ≤ 212) ?_ ?_
                ·
                  exact ⟨_,_,valid212⟩
                ·
                  exact ⟨_,_,valid213⟩
            ·
              refine bothValid (j ≤ 216) ?_ ?_
              ·
                refine bothValid (j ≤ 215) ?_ ?_
                ·
                  refine bothValid (j ≤ 214) ?_ ?_
                  ·
                    exact ⟨_,_,valid214⟩
                  ·
                    exact ⟨_,_,valid215⟩
                ·
                  exact ⟨_,_,valid216⟩
              ·
                refine bothValid (j ≤ 217) ?_ ?_
                ·
                  exact ⟨_,_,valid217⟩
                ·
                  exact ⟨_,_,valid218⟩
          ·
            refine bothValid (j ≤ 223) ?_ ?_
            ·
              refine bothValid (j ≤ 221) ?_ ?_
              ·
                refine bothValid (j ≤ 220) ?_ ?_
                ·
                  refine bothValid (j ≤ 219) ?_ ?_
                  ·
                    exact ⟨_,_,valid219⟩
                  ·
                    exact ⟨_,_,valid220⟩
                ·
                  exact ⟨_,_,valid221⟩
              ·
                refine bothValid (j ≤ 222) ?_ ?_
                ·
                  exact ⟨_,_,valid222⟩
                ·
                  exact ⟨_,_,valid223⟩
            ·
              refine bothValid (j ≤ 225) ?_ ?_
              ·
                refine bothValid (j ≤ 224) ?_ ?_
                ·
                  exact ⟨_,_,valid224⟩
                ·
                  exact ⟨_,_,valid225⟩
              ·
                refine bothValid (j ≤ 226) ?_ ?_
                ·
                  exact ⟨_,_,valid226⟩
                ·
                  exact ⟨_,_,valid227⟩
    ·
      refine bothValid (j ≤ 265) ?_ ?_
      ·
        refine bothValid (j ≤ 246) ?_ ?_
        ·
          refine bothValid (j ≤ 237) ?_ ?_
          ·
            refine bothValid (j ≤ 232) ?_ ?_
            ·
              refine bothValid (j ≤ 230) ?_ ?_
              ·
                refine bothValid (j ≤ 229) ?_ ?_
                ·
                  refine bothValid (j ≤ 228) ?_ ?_
                  ·
                    exact ⟨_,_,valid228⟩
                  ·
                    exact ⟨_,_,valid229⟩
                ·
                  exact ⟨_,_,valid230⟩
              ·
                refine bothValid (j ≤ 231) ?_ ?_
                ·
                  exact ⟨_,_,valid231⟩
                ·
                  exact ⟨_,_,valid232⟩
            ·
              refine bothValid (j ≤ 235) ?_ ?_
              ·
                refine bothValid (j ≤ 234) ?_ ?_
                ·
                  refine bothValid (j ≤ 233) ?_ ?_
                  ·
                    exact ⟨_,_,valid233⟩
                  ·
                    exact ⟨_,_,valid234⟩
                ·
                  exact ⟨_,_,valid235⟩
              ·
                refine bothValid (j ≤ 236) ?_ ?_
                ·
                  exact ⟨_,_,valid236⟩
                ·
                  exact ⟨_,_,valid237⟩
          ·
            refine bothValid (j ≤ 242) ?_ ?_
            ·
              refine bothValid (j ≤ 240) ?_ ?_
              ·
                refine bothValid (j ≤ 239) ?_ ?_
                ·
                  refine bothValid (j ≤ 238) ?_ ?_
                  ·
                    exact ⟨_,_,valid238⟩
                  ·
                    exact ⟨_,_,valid239⟩
                ·
                  exact ⟨_,_,valid240⟩
              ·
                refine bothValid (j ≤ 241) ?_ ?_
                ·
                  exact ⟨_,_,valid241⟩
                ·
                  exact ⟨_,_,valid242⟩
            ·
              refine bothValid (j ≤ 244) ?_ ?_
              ·
                refine bothValid (j ≤ 243) ?_ ?_
                ·
                  exact ⟨_,_,valid243⟩
                ·
                  exact ⟨_,_,valid244⟩
              ·
                refine bothValid (j ≤ 245) ?_ ?_
                ·
                  exact ⟨_,_,valid245⟩
                ·
                  exact ⟨_,_,valid246⟩
        ·
          refine bothValid (j ≤ 256) ?_ ?_
          ·
            refine bothValid (j ≤ 251) ?_ ?_
            ·
              refine bothValid (j ≤ 249) ?_ ?_
              ·
                refine bothValid (j ≤ 248) ?_ ?_
                ·
                  refine bothValid (j ≤ 247) ?_ ?_
                  ·
                    exact ⟨_,_,valid247⟩
                  ·
                    exact ⟨_,_,valid248⟩
                ·
                  exact ⟨_,_,valid249⟩
              ·
                refine bothValid (j ≤ 250) ?_ ?_
                ·
                  exact ⟨_,_,valid250⟩
                ·
                  exact ⟨_,_,valid251⟩
            ·
              refine bothValid (j ≤ 254) ?_ ?_
              ·
                refine bothValid (j ≤ 253) ?_ ?_
                ·
                  refine bothValid (j ≤ 252) ?_ ?_
                  ·
                    exact ⟨_,_,valid252⟩
                  ·
                    exact ⟨_,_,valid253⟩
                ·
                  exact ⟨_,_,valid254⟩
              ·
                refine bothValid (j ≤ 255) ?_ ?_
                ·
                  exact ⟨_,_,valid255⟩
                ·
                  exact ⟨_,_,valid256⟩
          ·
            refine bothValid (j ≤ 261) ?_ ?_
            ·
              refine bothValid (j ≤ 259) ?_ ?_
              ·
                refine bothValid (j ≤ 258) ?_ ?_
                ·
                  refine bothValid (j ≤ 257) ?_ ?_
                  ·
                    exact ⟨_,_,valid257⟩
                  ·
                    exact ⟨_,_,valid258⟩
                ·
                  exact ⟨_,_,valid259⟩
              ·
                refine bothValid (j ≤ 260) ?_ ?_
                ·
                  exact ⟨_,_,valid260⟩
                ·
                  exact ⟨_,_,valid261⟩
            ·
              refine bothValid (j ≤ 263) ?_ ?_
              ·
                refine bothValid (j ≤ 262) ?_ ?_
                ·
                  exact ⟨_,_,valid262⟩
                ·
                  exact ⟨_,_,valid263⟩
              ·
                refine bothValid (j ≤ 264) ?_ ?_
                ·
                  exact ⟨_,_,valid264⟩
                ·
                  exact ⟨_,_,valid265⟩
      ·
        refine bothValid (j ≤ 284) ?_ ?_
        ·
          refine bothValid (j ≤ 275) ?_ ?_
          ·
            refine bothValid (j ≤ 270) ?_ ?_
            ·
              refine bothValid (j ≤ 268) ?_ ?_
              ·
                refine bothValid (j ≤ 267) ?_ ?_
                ·
                  refine bothValid (j ≤ 266) ?_ ?_
                  ·
                    exact ⟨_,_,valid266⟩
                  ·
                    exact ⟨_,_,valid267⟩
                ·
                  exact ⟨_,_,valid268⟩
              ·
                refine bothValid (j ≤ 269) ?_ ?_
                ·
                  exact ⟨_,_,valid269⟩
                ·
                  exact ⟨_,_,valid270⟩
            ·
              refine bothValid (j ≤ 273) ?_ ?_
              ·
                refine bothValid (j ≤ 272) ?_ ?_
                ·
                  refine bothValid (j ≤ 271) ?_ ?_
                  ·
                    exact ⟨_,_,valid271⟩
                  ·
                    exact ⟨_,_,valid272⟩
                ·
                  exact ⟨_,_,valid273⟩
              ·
                refine bothValid (j ≤ 274) ?_ ?_
                ·
                  exact ⟨_,_,valid274⟩
                ·
                  exact ⟨_,_,valid275⟩
          ·
            refine bothValid (j ≤ 280) ?_ ?_
            ·
              refine bothValid (j ≤ 278) ?_ ?_
              ·
                refine bothValid (j ≤ 277) ?_ ?_
                ·
                  refine bothValid (j ≤ 276) ?_ ?_
                  ·
                    exact ⟨_,_,valid276⟩
                  ·
                    exact ⟨_,_,valid277⟩
                ·
                  exact ⟨_,_,valid278⟩
              ·
                refine bothValid (j ≤ 279) ?_ ?_
                ·
                  exact ⟨_,_,valid279⟩
                ·
                  exact ⟨_,_,valid280⟩
            ·
              refine bothValid (j ≤ 282) ?_ ?_
              ·
                refine bothValid (j ≤ 281) ?_ ?_
                ·
                  exact ⟨_,_,valid281⟩
                ·
                  exact ⟨_,_,valid282⟩
              ·
                refine bothValid (j ≤ 283) ?_ ?_
                ·
                  exact ⟨_,_,valid283⟩
                ·
                  exact ⟨_,_,valid284⟩
        ·
          refine bothValid (j ≤ 293) ?_ ?_
          ·
            refine bothValid (j ≤ 289) ?_ ?_
            ·
              refine bothValid (j ≤ 287) ?_ ?_
              ·
                refine bothValid (j ≤ 286) ?_ ?_
                ·
                  refine bothValid (j ≤ 285) ?_ ?_
                  ·
                    exact ⟨_,_,valid285⟩
                  ·
                    exact ⟨_,_,valid286⟩
                ·
                  exact ⟨_,_,valid287⟩
              ·
                refine bothValid (j ≤ 288) ?_ ?_
                ·
                  exact ⟨_,_,valid288⟩
                ·
                  exact ⟨_,_,valid289⟩
            ·
              refine bothValid (j ≤ 291) ?_ ?_
              ·
                refine bothValid (j ≤ 290) ?_ ?_
                ·
                  exact ⟨_,_,valid290⟩
                ·
                  exact ⟨_,_,valid291⟩
              ·
                refine bothValid (j ≤ 292) ?_ ?_
                ·
                  exact ⟨_,_,valid292⟩
                ·
                  exact ⟨_,_,valid293⟩
          ·
            refine bothValid (j ≤ 298) ?_ ?_
            ·
              refine bothValid (j ≤ 296) ?_ ?_
              ·
                refine bothValid (j ≤ 295) ?_ ?_
                ·
                  refine bothValid (j ≤ 294) ?_ ?_
                  ·
                    exact ⟨_,_,valid294⟩
                  ·
                    exact ⟨_,_,valid295⟩
                ·
                  exact ⟨_,_,valid296⟩
              ·
                refine bothValid (j ≤ 297) ?_ ?_
                ·
                  exact ⟨_,_,valid297⟩
                ·
                  exact ⟨_,_,valid298⟩
            ·
              refine bothValid (j ≤ 300) ?_ ?_
              ·
                refine bothValid (j ≤ 299) ?_ ?_
                ·
                  exact ⟨_,_,valid299⟩
                ·
                  exact ⟨_,_,valid300⟩
              ·
                refine bothValid (j ≤ 301) ?_ ?_
                ·
                  exact ⟨_,_,valid301⟩
                ·
                  exact ⟨_,_,valid302⟩
#print axioms certified

end Erdos151.Cap21.Nested.Trio
