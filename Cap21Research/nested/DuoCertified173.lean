import DuoBatch173_0
import DuoBatch173_1
import DuoBatch173_2
import DuoBatch173_3
import DuoBatch173_4
import DuoBatch173_5
import DuoBatch173_6
import DuoBatch173_7
import DuoBatch173_8
import DuoBatch173_9
import DuoBatch173_10
import DuoBatch173_11
import DuoBatch173_12
import DuoBatch173_13
import DuoBatch173_14
import DuoBatch173_15
import DuoBatch173_16
import DuoBatch173_17
import DuoBatch173_18
import DuoBatch173_19
import DuoBatch173_20
import DuoBatch173_21
import DuoBatch173_22
import DuoBatch173_23
import DuoBatch173_24
import DuoBatch173_25
import DuoBatch173_26
import DuoBatch173_27
import DuoBatch173_28
import DuoBatch173_29
import DuoBatch173_30
import DuoBatch173_31
import DuoBatch173_32
import DuoBatch173_33
import DuoBatch173_34
import DuoBatch173_35
import DuoBatch173_36
import DuoBatch173_37
import DuoBatch173_38
import DuoBatch173_39
import DuoBatch173_40
import DuoBatch173_41
import DuoBatch173_42
import DuoBatch173_43
import DuoBatch173_44
import DuoBatch173_45
import DuoBatch173_46
import DuoBatch173_47
import DuoBatch173_48
import DuoBatch173_49
import DuoBatch173_50
import DuoBatch173_51
import DuoBatch173_52
import DuoBatch173_53
import DuoBatch173_54
import DuoBatch173_55
import DuoBatch173_56
import DuoBatch173_57
import DuoBatch173_58
import DuoSelector173

namespace Erdos151.Cap21.Nested.Duo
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
  refine bothValid (j ≤ 116) ?_ ?_
  ·
    refine bothValid (j ≤ 58) ?_ ?_
    ·
      refine bothValid (j ≤ 29) ?_ ?_
      ·
        refine bothValid (j ≤ 14) ?_ ?_
        ·
          refine bothValid (j ≤ 7) ?_ ?_
          ·
            refine bothValid (j ≤ 3) ?_ ?_
            ·
              refine bothValid (j ≤ 1) ?_ ?_
              ·
                refine bothValid (j ≤ 0) ?_ ?_
                ·
                  exact ⟨_,_,valid0⟩
                ·
                  exact ⟨_,_,valid1⟩
              ·
                refine bothValid (j ≤ 2) ?_ ?_
                ·
                  exact ⟨_,_,valid2⟩
                ·
                  exact ⟨_,_,valid3⟩
            ·
              refine bothValid (j ≤ 5) ?_ ?_
              ·
                refine bothValid (j ≤ 4) ?_ ?_
                ·
                  exact ⟨_,_,valid4⟩
                ·
                  exact ⟨_,_,valid5⟩
              ·
                refine bothValid (j ≤ 6) ?_ ?_
                ·
                  exact ⟨_,_,valid6⟩
                ·
                  exact ⟨_,_,valid7⟩
          ·
            refine bothValid (j ≤ 11) ?_ ?_
            ·
              refine bothValid (j ≤ 9) ?_ ?_
              ·
                refine bothValid (j ≤ 8) ?_ ?_
                ·
                  exact ⟨_,_,valid8⟩
                ·
                  exact ⟨_,_,valid9⟩
              ·
                refine bothValid (j ≤ 10) ?_ ?_
                ·
                  exact ⟨_,_,valid10⟩
                ·
                  exact ⟨_,_,valid11⟩
            ·
              refine bothValid (j ≤ 13) ?_ ?_
              ·
                refine bothValid (j ≤ 12) ?_ ?_
                ·
                  exact ⟨_,_,valid12⟩
                ·
                  exact ⟨_,_,valid13⟩
              ·
                exact ⟨_,_,valid14⟩
        ·
          refine bothValid (j ≤ 22) ?_ ?_
          ·
            refine bothValid (j ≤ 18) ?_ ?_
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
              refine bothValid (j ≤ 20) ?_ ?_
              ·
                refine bothValid (j ≤ 19) ?_ ?_
                ·
                  exact ⟨_,_,valid19⟩
                ·
                  exact ⟨_,_,valid20⟩
              ·
                refine bothValid (j ≤ 21) ?_ ?_
                ·
                  exact ⟨_,_,valid21⟩
                ·
                  exact ⟨_,_,valid22⟩
          ·
            refine bothValid (j ≤ 26) ?_ ?_
            ·
              refine bothValid (j ≤ 24) ?_ ?_
              ·
                refine bothValid (j ≤ 23) ?_ ?_
                ·
                  exact ⟨_,_,valid23⟩
                ·
                  exact ⟨_,_,valid24⟩
              ·
                refine bothValid (j ≤ 25) ?_ ?_
                ·
                  exact ⟨_,_,valid25⟩
                ·
                  exact ⟨_,_,valid26⟩
            ·
              refine bothValid (j ≤ 28) ?_ ?_
              ·
                refine bothValid (j ≤ 27) ?_ ?_
                ·
                  exact ⟨_,_,valid27⟩
                ·
                  exact ⟨_,_,valid28⟩
              ·
                exact ⟨_,_,valid29⟩
      ·
        refine bothValid (j ≤ 44) ?_ ?_
        ·
          refine bothValid (j ≤ 37) ?_ ?_
          ·
            refine bothValid (j ≤ 33) ?_ ?_
            ·
              refine bothValid (j ≤ 31) ?_ ?_
              ·
                refine bothValid (j ≤ 30) ?_ ?_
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
            refine bothValid (j ≤ 41) ?_ ?_
            ·
              refine bothValid (j ≤ 39) ?_ ?_
              ·
                refine bothValid (j ≤ 38) ?_ ?_
                ·
                  exact ⟨_,_,valid38⟩
                ·
                  exact ⟨_,_,valid39⟩
              ·
                refine bothValid (j ≤ 40) ?_ ?_
                ·
                  exact ⟨_,_,valid40⟩
                ·
                  exact ⟨_,_,valid41⟩
            ·
              refine bothValid (j ≤ 43) ?_ ?_
              ·
                refine bothValid (j ≤ 42) ?_ ?_
                ·
                  exact ⟨_,_,valid42⟩
                ·
                  exact ⟨_,_,valid43⟩
              ·
                exact ⟨_,_,valid44⟩
        ·
          refine bothValid (j ≤ 51) ?_ ?_
          ·
            refine bothValid (j ≤ 48) ?_ ?_
            ·
              refine bothValid (j ≤ 46) ?_ ?_
              ·
                refine bothValid (j ≤ 45) ?_ ?_
                ·
                  exact ⟨_,_,valid45⟩
                ·
                  exact ⟨_,_,valid46⟩
              ·
                refine bothValid (j ≤ 47) ?_ ?_
                ·
                  exact ⟨_,_,valid47⟩
                ·
                  exact ⟨_,_,valid48⟩
            ·
              refine bothValid (j ≤ 50) ?_ ?_
              ·
                refine bothValid (j ≤ 49) ?_ ?_
                ·
                  exact ⟨_,_,valid49⟩
                ·
                  exact ⟨_,_,valid50⟩
              ·
                exact ⟨_,_,valid51⟩
          ·
            refine bothValid (j ≤ 55) ?_ ?_
            ·
              refine bothValid (j ≤ 53) ?_ ?_
              ·
                refine bothValid (j ≤ 52) ?_ ?_
                ·
                  exact ⟨_,_,valid52⟩
                ·
                  exact ⟨_,_,valid53⟩
              ·
                refine bothValid (j ≤ 54) ?_ ?_
                ·
                  exact ⟨_,_,valid54⟩
                ·
                  exact ⟨_,_,valid55⟩
            ·
              refine bothValid (j ≤ 57) ?_ ?_
              ·
                refine bothValid (j ≤ 56) ?_ ?_
                ·
                  exact ⟨_,_,valid56⟩
                ·
                  exact ⟨_,_,valid57⟩
              ·
                exact ⟨_,_,valid58⟩
    ·
      refine bothValid (j ≤ 87) ?_ ?_
      ·
        refine bothValid (j ≤ 73) ?_ ?_
        ·
          refine bothValid (j ≤ 66) ?_ ?_
          ·
            refine bothValid (j ≤ 62) ?_ ?_
            ·
              refine bothValid (j ≤ 60) ?_ ?_
              ·
                refine bothValid (j ≤ 59) ?_ ?_
                ·
                  exact ⟨_,_,valid59⟩
                ·
                  exact ⟨_,_,valid60⟩
              ·
                refine bothValid (j ≤ 61) ?_ ?_
                ·
                  exact ⟨_,_,valid61⟩
                ·
                  exact ⟨_,_,valid62⟩
            ·
              refine bothValid (j ≤ 64) ?_ ?_
              ·
                refine bothValid (j ≤ 63) ?_ ?_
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
            refine bothValid (j ≤ 70) ?_ ?_
            ·
              refine bothValid (j ≤ 68) ?_ ?_
              ·
                refine bothValid (j ≤ 67) ?_ ?_
                ·
                  exact ⟨_,_,valid67⟩
                ·
                  exact ⟨_,_,valid68⟩
              ·
                refine bothValid (j ≤ 69) ?_ ?_
                ·
                  exact ⟨_,_,valid69⟩
                ·
                  exact ⟨_,_,valid70⟩
            ·
              refine bothValid (j ≤ 72) ?_ ?_
              ·
                refine bothValid (j ≤ 71) ?_ ?_
                ·
                  exact ⟨_,_,valid71⟩
                ·
                  exact ⟨_,_,valid72⟩
              ·
                exact ⟨_,_,valid73⟩
        ·
          refine bothValid (j ≤ 80) ?_ ?_
          ·
            refine bothValid (j ≤ 77) ?_ ?_
            ·
              refine bothValid (j ≤ 75) ?_ ?_
              ·
                refine bothValid (j ≤ 74) ?_ ?_
                ·
                  exact ⟨_,_,valid74⟩
                ·
                  exact ⟨_,_,valid75⟩
              ·
                refine bothValid (j ≤ 76) ?_ ?_
                ·
                  exact ⟨_,_,valid76⟩
                ·
                  exact ⟨_,_,valid77⟩
            ·
              refine bothValid (j ≤ 79) ?_ ?_
              ·
                refine bothValid (j ≤ 78) ?_ ?_
                ·
                  exact ⟨_,_,valid78⟩
                ·
                  exact ⟨_,_,valid79⟩
              ·
                exact ⟨_,_,valid80⟩
          ·
            refine bothValid (j ≤ 84) ?_ ?_
            ·
              refine bothValid (j ≤ 82) ?_ ?_
              ·
                refine bothValid (j ≤ 81) ?_ ?_
                ·
                  exact ⟨_,_,valid81⟩
                ·
                  exact ⟨_,_,valid82⟩
              ·
                refine bothValid (j ≤ 83) ?_ ?_
                ·
                  exact ⟨_,_,valid83⟩
                ·
                  exact ⟨_,_,valid84⟩
            ·
              refine bothValid (j ≤ 86) ?_ ?_
              ·
                refine bothValid (j ≤ 85) ?_ ?_
                ·
                  exact ⟨_,_,valid85⟩
                ·
                  exact ⟨_,_,valid86⟩
              ·
                exact ⟨_,_,valid87⟩
      ·
        refine bothValid (j ≤ 102) ?_ ?_
        ·
          refine bothValid (j ≤ 95) ?_ ?_
          ·
            refine bothValid (j ≤ 91) ?_ ?_
            ·
              refine bothValid (j ≤ 89) ?_ ?_
              ·
                refine bothValid (j ≤ 88) ?_ ?_
                ·
                  exact ⟨_,_,valid88⟩
                ·
                  exact ⟨_,_,valid89⟩
              ·
                refine bothValid (j ≤ 90) ?_ ?_
                ·
                  exact ⟨_,_,valid90⟩
                ·
                  exact ⟨_,_,valid91⟩
            ·
              refine bothValid (j ≤ 93) ?_ ?_
              ·
                refine bothValid (j ≤ 92) ?_ ?_
                ·
                  exact ⟨_,_,valid92⟩
                ·
                  exact ⟨_,_,valid93⟩
              ·
                refine bothValid (j ≤ 94) ?_ ?_
                ·
                  exact ⟨_,_,valid94⟩
                ·
                  exact ⟨_,_,valid95⟩
          ·
            refine bothValid (j ≤ 99) ?_ ?_
            ·
              refine bothValid (j ≤ 97) ?_ ?_
              ·
                refine bothValid (j ≤ 96) ?_ ?_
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
          refine bothValid (j ≤ 109) ?_ ?_
          ·
            refine bothValid (j ≤ 106) ?_ ?_
            ·
              refine bothValid (j ≤ 104) ?_ ?_
              ·
                refine bothValid (j ≤ 103) ?_ ?_
                ·
                  exact ⟨_,_,valid103⟩
                ·
                  exact ⟨_,_,valid104⟩
              ·
                refine bothValid (j ≤ 105) ?_ ?_
                ·
                  exact ⟨_,_,valid105⟩
                ·
                  exact ⟨_,_,valid106⟩
            ·
              refine bothValid (j ≤ 108) ?_ ?_
              ·
                refine bothValid (j ≤ 107) ?_ ?_
                ·
                  exact ⟨_,_,valid107⟩
                ·
                  exact ⟨_,_,valid108⟩
              ·
                exact ⟨_,_,valid109⟩
          ·
            refine bothValid (j ≤ 113) ?_ ?_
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
    refine bothValid (j ≤ 175) ?_ ?_
    ·
      refine bothValid (j ≤ 146) ?_ ?_
      ·
        refine bothValid (j ≤ 131) ?_ ?_
        ·
          refine bothValid (j ≤ 124) ?_ ?_
          ·
            refine bothValid (j ≤ 120) ?_ ?_
            ·
              refine bothValid (j ≤ 118) ?_ ?_
              ·
                refine bothValid (j ≤ 117) ?_ ?_
                ·
                  exact ⟨_,_,valid117⟩
                ·
                  exact ⟨_,_,valid118⟩
              ·
                refine bothValid (j ≤ 119) ?_ ?_
                ·
                  exact ⟨_,_,valid119⟩
                ·
                  exact ⟨_,_,valid120⟩
            ·
              refine bothValid (j ≤ 122) ?_ ?_
              ·
                refine bothValid (j ≤ 121) ?_ ?_
                ·
                  exact ⟨_,_,valid121⟩
                ·
                  exact ⟨_,_,valid122⟩
              ·
                refine bothValid (j ≤ 123) ?_ ?_
                ·
                  exact ⟨_,_,valid123⟩
                ·
                  exact ⟨_,_,valid124⟩
          ·
            refine bothValid (j ≤ 128) ?_ ?_
            ·
              refine bothValid (j ≤ 126) ?_ ?_
              ·
                refine bothValid (j ≤ 125) ?_ ?_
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
                exact ⟨_,_,valid131⟩
        ·
          refine bothValid (j ≤ 139) ?_ ?_
          ·
            refine bothValid (j ≤ 135) ?_ ?_
            ·
              refine bothValid (j ≤ 133) ?_ ?_
              ·
                refine bothValid (j ≤ 132) ?_ ?_
                ·
                  exact ⟨_,_,valid132⟩
                ·
                  exact ⟨_,_,valid133⟩
              ·
                refine bothValid (j ≤ 134) ?_ ?_
                ·
                  exact ⟨_,_,valid134⟩
                ·
                  exact ⟨_,_,valid135⟩
            ·
              refine bothValid (j ≤ 137) ?_ ?_
              ·
                refine bothValid (j ≤ 136) ?_ ?_
                ·
                  exact ⟨_,_,valid136⟩
                ·
                  exact ⟨_,_,valid137⟩
              ·
                refine bothValid (j ≤ 138) ?_ ?_
                ·
                  exact ⟨_,_,valid138⟩
                ·
                  exact ⟨_,_,valid139⟩
          ·
            refine bothValid (j ≤ 143) ?_ ?_
            ·
              refine bothValid (j ≤ 141) ?_ ?_
              ·
                refine bothValid (j ≤ 140) ?_ ?_
                ·
                  exact ⟨_,_,valid140⟩
                ·
                  exact ⟨_,_,valid141⟩
              ·
                refine bothValid (j ≤ 142) ?_ ?_
                ·
                  exact ⟨_,_,valid142⟩
                ·
                  exact ⟨_,_,valid143⟩
            ·
              refine bothValid (j ≤ 145) ?_ ?_
              ·
                refine bothValid (j ≤ 144) ?_ ?_
                ·
                  exact ⟨_,_,valid144⟩
                ·
                  exact ⟨_,_,valid145⟩
              ·
                exact ⟨_,_,valid146⟩
      ·
        refine bothValid (j ≤ 161) ?_ ?_
        ·
          refine bothValid (j ≤ 154) ?_ ?_
          ·
            refine bothValid (j ≤ 150) ?_ ?_
            ·
              refine bothValid (j ≤ 148) ?_ ?_
              ·
                refine bothValid (j ≤ 147) ?_ ?_
                ·
                  exact ⟨_,_,valid147⟩
                ·
                  exact ⟨_,_,valid148⟩
              ·
                refine bothValid (j ≤ 149) ?_ ?_
                ·
                  exact ⟨_,_,valid149⟩
                ·
                  exact ⟨_,_,valid150⟩
            ·
              refine bothValid (j ≤ 152) ?_ ?_
              ·
                refine bothValid (j ≤ 151) ?_ ?_
                ·
                  exact ⟨_,_,valid151⟩
                ·
                  exact ⟨_,_,valid152⟩
              ·
                refine bothValid (j ≤ 153) ?_ ?_
                ·
                  exact ⟨_,_,valid153⟩
                ·
                  exact ⟨_,_,valid154⟩
          ·
            refine bothValid (j ≤ 158) ?_ ?_
            ·
              refine bothValid (j ≤ 156) ?_ ?_
              ·
                refine bothValid (j ≤ 155) ?_ ?_
                ·
                  exact ⟨_,_,valid155⟩
                ·
                  exact ⟨_,_,valid156⟩
              ·
                refine bothValid (j ≤ 157) ?_ ?_
                ·
                  exact ⟨_,_,valid157⟩
                ·
                  exact ⟨_,_,valid158⟩
            ·
              refine bothValid (j ≤ 160) ?_ ?_
              ·
                refine bothValid (j ≤ 159) ?_ ?_
                ·
                  exact ⟨_,_,valid159⟩
                ·
                  exact ⟨_,_,valid160⟩
              ·
                exact ⟨_,_,valid161⟩
        ·
          refine bothValid (j ≤ 168) ?_ ?_
          ·
            refine bothValid (j ≤ 165) ?_ ?_
            ·
              refine bothValid (j ≤ 163) ?_ ?_
              ·
                refine bothValid (j ≤ 162) ?_ ?_
                ·
                  exact ⟨_,_,valid162⟩
                ·
                  exact ⟨_,_,valid163⟩
              ·
                refine bothValid (j ≤ 164) ?_ ?_
                ·
                  exact ⟨_,_,valid164⟩
                ·
                  exact ⟨_,_,valid165⟩
            ·
              refine bothValid (j ≤ 167) ?_ ?_
              ·
                refine bothValid (j ≤ 166) ?_ ?_
                ·
                  exact ⟨_,_,valid166⟩
                ·
                  exact ⟨_,_,valid167⟩
              ·
                exact ⟨_,_,valid168⟩
          ·
            refine bothValid (j ≤ 172) ?_ ?_
            ·
              refine bothValid (j ≤ 170) ?_ ?_
              ·
                refine bothValid (j ≤ 169) ?_ ?_
                ·
                  exact ⟨_,_,valid169⟩
                ·
                  exact ⟨_,_,valid170⟩
              ·
                refine bothValid (j ≤ 171) ?_ ?_
                ·
                  exact ⟨_,_,valid171⟩
                ·
                  exact ⟨_,_,valid172⟩
            ·
              refine bothValid (j ≤ 174) ?_ ?_
              ·
                refine bothValid (j ≤ 173) ?_ ?_
                ·
                  exact ⟨_,_,valid173⟩
                ·
                  exact ⟨_,_,valid174⟩
              ·
                exact ⟨_,_,valid175⟩
    ·
      refine bothValid (j ≤ 204) ?_ ?_
      ·
        refine bothValid (j ≤ 190) ?_ ?_
        ·
          refine bothValid (j ≤ 183) ?_ ?_
          ·
            refine bothValid (j ≤ 179) ?_ ?_
            ·
              refine bothValid (j ≤ 177) ?_ ?_
              ·
                refine bothValid (j ≤ 176) ?_ ?_
                ·
                  exact ⟨_,_,valid176⟩
                ·
                  exact ⟨_,_,valid177⟩
              ·
                refine bothValid (j ≤ 178) ?_ ?_
                ·
                  exact ⟨_,_,valid178⟩
                ·
                  exact ⟨_,_,valid179⟩
            ·
              refine bothValid (j ≤ 181) ?_ ?_
              ·
                refine bothValid (j ≤ 180) ?_ ?_
                ·
                  exact ⟨_,_,valid180⟩
                ·
                  exact ⟨_,_,valid181⟩
              ·
                refine bothValid (j ≤ 182) ?_ ?_
                ·
                  exact ⟨_,_,valid182⟩
                ·
                  exact ⟨_,_,valid183⟩
          ·
            refine bothValid (j ≤ 187) ?_ ?_
            ·
              refine bothValid (j ≤ 185) ?_ ?_
              ·
                refine bothValid (j ≤ 184) ?_ ?_
                ·
                  exact ⟨_,_,valid184⟩
                ·
                  exact ⟨_,_,valid185⟩
              ·
                refine bothValid (j ≤ 186) ?_ ?_
                ·
                  exact ⟨_,_,valid186⟩
                ·
                  exact ⟨_,_,valid187⟩
            ·
              refine bothValid (j ≤ 189) ?_ ?_
              ·
                refine bothValid (j ≤ 188) ?_ ?_
                ·
                  exact ⟨_,_,valid188⟩
                ·
                  exact ⟨_,_,valid189⟩
              ·
                exact ⟨_,_,valid190⟩
        ·
          refine bothValid (j ≤ 197) ?_ ?_
          ·
            refine bothValid (j ≤ 194) ?_ ?_
            ·
              refine bothValid (j ≤ 192) ?_ ?_
              ·
                refine bothValid (j ≤ 191) ?_ ?_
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
            refine bothValid (j ≤ 201) ?_ ?_
            ·
              refine bothValid (j ≤ 199) ?_ ?_
              ·
                refine bothValid (j ≤ 198) ?_ ?_
                ·
                  exact ⟨_,_,valid198⟩
                ·
                  exact ⟨_,_,valid199⟩
              ·
                refine bothValid (j ≤ 200) ?_ ?_
                ·
                  exact ⟨_,_,valid200⟩
                ·
                  exact ⟨_,_,valid201⟩
            ·
              refine bothValid (j ≤ 203) ?_ ?_
              ·
                refine bothValid (j ≤ 202) ?_ ?_
                ·
                  exact ⟨_,_,valid202⟩
                ·
                  exact ⟨_,_,valid203⟩
              ·
                exact ⟨_,_,valid204⟩
      ·
        refine bothValid (j ≤ 219) ?_ ?_
        ·
          refine bothValid (j ≤ 212) ?_ ?_
          ·
            refine bothValid (j ≤ 208) ?_ ?_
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
              refine bothValid (j ≤ 210) ?_ ?_
              ·
                refine bothValid (j ≤ 209) ?_ ?_
                ·
                  exact ⟨_,_,valid209⟩
                ·
                  exact ⟨_,_,valid210⟩
              ·
                refine bothValid (j ≤ 211) ?_ ?_
                ·
                  exact ⟨_,_,valid211⟩
                ·
                  exact ⟨_,_,valid212⟩
          ·
            refine bothValid (j ≤ 216) ?_ ?_
            ·
              refine bothValid (j ≤ 214) ?_ ?_
              ·
                refine bothValid (j ≤ 213) ?_ ?_
                ·
                  exact ⟨_,_,valid213⟩
                ·
                  exact ⟨_,_,valid214⟩
              ·
                refine bothValid (j ≤ 215) ?_ ?_
                ·
                  exact ⟨_,_,valid215⟩
                ·
                  exact ⟨_,_,valid216⟩
            ·
              refine bothValid (j ≤ 218) ?_ ?_
              ·
                refine bothValid (j ≤ 217) ?_ ?_
                ·
                  exact ⟨_,_,valid217⟩
                ·
                  exact ⟨_,_,valid218⟩
              ·
                exact ⟨_,_,valid219⟩
        ·
          refine bothValid (j ≤ 226) ?_ ?_
          ·
            refine bothValid (j ≤ 223) ?_ ?_
            ·
              refine bothValid (j ≤ 221) ?_ ?_
              ·
                refine bothValid (j ≤ 220) ?_ ?_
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
                exact ⟨_,_,valid226⟩
          ·
            refine bothValid (j ≤ 230) ?_ ?_
            ·
              refine bothValid (j ≤ 228) ?_ ?_
              ·
                refine bothValid (j ≤ 227) ?_ ?_
                ·
                  exact ⟨_,_,valid227⟩
                ·
                  exact ⟨_,_,valid228⟩
              ·
                refine bothValid (j ≤ 229) ?_ ?_
                ·
                  exact ⟨_,_,valid229⟩
                ·
                  exact ⟨_,_,valid230⟩
            ·
              refine bothValid (j ≤ 232) ?_ ?_
              ·
                refine bothValid (j ≤ 231) ?_ ?_
                ·
                  exact ⟨_,_,valid231⟩
                ·
                  exact ⟨_,_,valid232⟩
              ·
                exact ⟨_,_,valid233⟩
#print axioms certified

end Erdos151.Cap21.Nested.Duo
