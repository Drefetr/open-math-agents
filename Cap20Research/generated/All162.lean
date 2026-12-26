import Select162
import Support162_20
import Support162_21
import Support162_22
import Support162_23
import Support162_24
import Support162_25
import Support162_26
import Support162_27
import Support162_28
import Support162_29
import Support162_30
import Support162_31
import Support162_32
import Support162_33
import Support162_34
import Support162_35
import Support162_36
import Support162_37
import Support162_38
import Support162_39
import Support162_40
import Support162_41
import Support162_42
import Support162_43
import Support162_44
import Support162_45
import Support162_46
import Support162_47
import Support162_48
import Support162_49
import Support162_50
import Support162_51
import Support162_52
import Support162_53
import Support162_54
import Support162_55
import Support162_56
import Support162_57
import Support162_58
import Support162_59
import Support162_60
import Support162_61
import Support162_62
import Support162_63
import Support162_64
import Support162_65
import Support162_66
import Support162_67
import Support162_68
import Support162_69
import Support162_70
import Support162_71
import Support162_72
import Support162_73
import Support162_74
import Support162_75
import Support162_76
import Support162_77
import Support162_78
import Support162_79
import Support162_80
import Support162_81
import Support162_82
import Support162_83
import Support162_84
import Support162_85
import Support162_86
import Support162_87
import Support162_88
import Support162_89
import Support162_90
import Support162_91
import Support162_92
import Support162_93
import Support162_94
import Support162_95
import Support162_96
import Support162_97
import Support162_98
import Support162_99
import Support162_100
import Support162_101
import Support162_102
import Support162_103
import Support162_104
import Support162_105
import Support162_106
import Support162_107
import Support162_108
import Support162_109
import Support162_110
import Support162_111
import Support162_112
import Support162_113
import Support162_114
import Support162_115
import Support162_116
import Support162_117
import Support162_118
import Support162_119
import Support162_120
import Support162_121
import Support162_122
import Support162_123
import Support162_124
import Support162_125
import Support162_126
import Support162_127
import Support162_128
import Support162_129
import Support162_130
import Support162_131
import Support162_132
import Support162_133
import Support162_134
import Support162_135
import Support162_136
import Support162_137
import Support162_138
import Support162_139
import Support162_140
import Support162_141
import Support162_142
import Support162_143
import Support162_144
import Support162_145
import Support162_146
import Support162_147
import Support162_148
import Support162_149
import Support162_150
import Support162_151
import Support162_152
import Support162_153
import Support162_154
import Support162_155
import Support162_156
import Support162_157
import Support162_158
import Support162_159
import Support162_160
import Support162_161
import Support162_162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 162 → (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k) s := by
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 20) (u := 162) support20 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 21) (u := 162) support21 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 22) (u := 162) support22 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 23) (u := 162) support23 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 24) (u := 162) support24 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 25) (u := 162) support25 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 26) (u := 162) support26 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 27) (u := 162) support27 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 28) (u := 162) support28 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 29) (u := 162) support29 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 30) (u := 162) support30 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 31) (u := 162) support31 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 32) (u := 162) support32 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 33) (u := 162) support33 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 34) (u := 162) support34 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 35) (u := 162) support35 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 36) (u := 162) support36 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 37) (u := 162) support37 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 38) (u := 162) support38 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 39) (u := 162) support39 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 40) (u := 162) support40 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 41) (u := 162) support41 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 42) (u := 162) support42 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 43) (u := 162) support43 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 44) (u := 162) support44 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 45) (u := 162) support45 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 46) (u := 162) support46 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 47) (u := 162) support47 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 48) (u := 162) support48 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 49) (u := 162) support49 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 50) (u := 162) support50 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 51) (u := 162) support51 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 52) (u := 162) support52 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 53) (u := 162) support53 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 54) (u := 162) support54 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 55) (u := 162) support55 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 56) (u := 162) support56 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 57) (u := 162) support57 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 58) (u := 162) support58 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 59) (u := 162) support59 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 60) (u := 162) support60 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 61) (u := 162) support61 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 62) (u := 162) support62 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 63) (u := 162) support63 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 64) (u := 162) support64 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 65) (u := 162) support65 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 66) (u := 162) support66 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 67) (u := 162) support67 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 68) (u := 162) support68 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 69) (u := 162) support69 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 70) (u := 162) support70 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 71) (u := 162) support71 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 72) (u := 162) support72 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 73) (u := 162) support73 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 74) (u := 162) support74 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 75) (u := 162) support75 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 76) (u := 162) support76 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 77) (u := 162) support77 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 78) (u := 162) support78 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 79) (u := 162) support79 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 80) (u := 162) support80 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 81) (u := 162) support81 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 82) (u := 162) support82 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 83) (u := 162) support83 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 84) (u := 162) support84 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 85) (u := 162) support85 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 86) (u := 162) support86 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 87) (u := 162) support87 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 88) (u := 162) support88 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 89) (u := 162) support89 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 90) (u := 162) support90 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 91) (u := 162) support91 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 92) (u := 162) support92 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 93) (u := 162) support93 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 94) (u := 162) support94 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 95) (u := 162) support95 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 96) (u := 162) support96 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 97) (u := 162) support97 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 98) (u := 162) support98 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 99) (u := 162) support99 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 100) (u := 162) support100 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 101) (u := 162) support101 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 102) (u := 162) support102 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 103) (u := 162) support103 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 104) (u := 162) support104 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 105) (u := 162) support105 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 106) (u := 162) support106 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 107) (u := 162) support107 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 108) (u := 162) support108 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 109) (u := 162) support109 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 110) (u := 162) support110 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 111) (u := 162) support111 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 112) (u := 162) support112 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 113) (u := 162) support113 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 114) (u := 162) support114 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 115) (u := 162) support115 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 116) (u := 162) support116 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 117) (u := 162) support117 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 118) (u := 162) support118 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 119) (u := 162) support119 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 120) (u := 162) support120 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 121) (u := 162) support121 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 122) (u := 162) support122 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 123) (u := 162) support123 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 124) (u := 162) support124 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 125) (u := 162) support125 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 126) (u := 162) support126 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 127) (u := 162) support127 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 128) (u := 162) support128 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 129) (u := 162) support129 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 130) (u := 162) support130 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 131) (u := 162) support131 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 132) (u := 162) support132 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 133) (u := 162) support133 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 134) (u := 162) support134 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 135) (u := 162) support135 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 136) (u := 162) support136 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 137) (u := 162) support137 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 138) (u := 162) support138 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 139) (u := 162) support139 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 140) (u := 162) support140 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 141) (u := 162) support141 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 142) (u := 162) support142 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 143) (u := 162) support143 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 144) (u := 162) support144 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 145) (u := 162) support145 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 146) (u := 162) support146 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 147) (u := 162) support147 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 148) (u := 162) support148 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 149) (u := 162) support149 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 150) (u := 162) support150 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 151) (u := 162) support151 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 152) (u := 162) support152 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 153) (u := 162) support153 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 154) (u := 162) support154 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 155) (u := 162) support155 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 156) (u := 162) support156 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 157) (u := 162) support157 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 158) (u := 162) support158 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 159) (u := 162) support159 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 160) (u := 162) support160 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 161) (u := 162) support161 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 162) (u := 162) support162 ?_
  intro i h₁ h₂
  omega
theorem covered162 : Covered := by
  intro s k lo hi
  exact allRowsValid s (by omega) hi k (by omega) (by omega) valid
#print axioms covered162

end Erdos151.Cap20.Replay
