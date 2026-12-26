import Select179
import Support179_20
import Support179_21
import Support179_22
import Support179_23
import Support179_24
import Support179_25
import Support179_26
import Support179_27
import Support179_28
import Support179_29
import Support179_30
import Support179_31
import Support179_32
import Support179_33
import Support179_34
import Support179_35
import Support179_36
import Support179_37
import Support179_38
import Support179_39
import Support179_40
import Support179_41
import Support179_42
import Support179_43
import Support179_44
import Support179_45
import Support179_46
import Support179_47
import Support179_48
import Support179_49
import Support179_50
import Support179_51
import Support179_52
import Support179_53
import Support179_54
import Support179_55
import Support179_56
import Support179_57
import Support179_58
import Support179_59
import Support179_60
import Support179_61
import Support179_62
import Support179_63
import Support179_64
import Support179_65
import Support179_66
import Support179_67
import Support179_68
import Support179_69
import Support179_70
import Support179_71
import Support179_72
import Support179_73
import Support179_74
import Support179_75
import Support179_76
import Support179_77
import Support179_78
import Support179_79
import Support179_80
import Support179_81
import Support179_82
import Support179_83
import Support179_84
import Support179_85
import Support179_86
import Support179_87
import Support179_88
import Support179_89
import Support179_90
import Support179_91
import Support179_92
import Support179_93
import Support179_94
import Support179_95
import Support179_96
import Support179_97
import Support179_98
import Support179_99
import Support179_100
import Support179_101
import Support179_102
import Support179_103
import Support179_104
import Support179_105
import Support179_106
import Support179_107
import Support179_108
import Support179_109
import Support179_110
import Support179_111
import Support179_112
import Support179_113
import Support179_114
import Support179_115
import Support179_116
import Support179_117
import Support179_118
import Support179_119
import Support179_120
import Support179_121
import Support179_122
import Support179_123
import Support179_124
import Support179_125
import Support179_126
import Support179_127
import Support179_128
import Support179_129
import Support179_130
import Support179_131
import Support179_132
import Support179_133
import Support179_134
import Support179_135
import Support179_136
import Support179_137
import Support179_138
import Support179_139
import Support179_140
import Support179_141
import Support179_142
import Support179_143
import Support179_144
import Support179_145
import Support179_146
import Support179_147
import Support179_148
import Support179_149
import Support179_150
import Support179_151
import Support179_152
import Support179_153
import Support179_154
import Support179_155
import Support179_156
import Support179_157
import Support179_158
import Support179_159
import Support179_160
import Support179_161
import Support179_162
import Support179_163
import Support179_164
import Support179_165
import Support179_166
import Support179_167
import Support179_168
import Support179_169
import Support179_170
import Support179_171
import Support179_172
import Support179_173
import Support179_174
import Support179_175
import Support179_176
import Support179_177
import Support179_178
import Support179_179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem allRowsValid : ∀ s, 20 ≤ s → s ≤ 179 → (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k) s := by
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 20) (u := 179) support20 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 21) (u := 179) support21 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 22) (u := 179) support22 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 23) (u := 179) support23 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 24) (u := 179) support24 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 25) (u := 179) support25 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 26) (u := 179) support26 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 27) (u := 179) support27 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 28) (u := 179) support28 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 29) (u := 179) support29 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 30) (u := 179) support30 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 31) (u := 179) support31 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 32) (u := 179) support32 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 33) (u := 179) support33 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 34) (u := 179) support34 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 35) (u := 179) support35 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 36) (u := 179) support36 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 37) (u := 179) support37 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 38) (u := 179) support38 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 39) (u := 179) support39 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 40) (u := 179) support40 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 41) (u := 179) support41 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 42) (u := 179) support42 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 43) (u := 179) support43 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 44) (u := 179) support44 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 45) (u := 179) support45 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 46) (u := 179) support46 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 47) (u := 179) support47 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 48) (u := 179) support48 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 49) (u := 179) support49 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 50) (u := 179) support50 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 51) (u := 179) support51 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 52) (u := 179) support52 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 53) (u := 179) support53 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 54) (u := 179) support54 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 55) (u := 179) support55 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 56) (u := 179) support56 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 57) (u := 179) support57 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 58) (u := 179) support58 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 59) (u := 179) support59 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 60) (u := 179) support60 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 61) (u := 179) support61 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 62) (u := 179) support62 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 63) (u := 179) support63 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 64) (u := 179) support64 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 65) (u := 179) support65 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 66) (u := 179) support66 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 67) (u := 179) support67 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 68) (u := 179) support68 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 69) (u := 179) support69 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 70) (u := 179) support70 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 71) (u := 179) support71 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 72) (u := 179) support72 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 73) (u := 179) support73 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 74) (u := 179) support74 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 75) (u := 179) support75 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 76) (u := 179) support76 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 77) (u := 179) support77 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 78) (u := 179) support78 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 79) (u := 179) support79 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 80) (u := 179) support80 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 81) (u := 179) support81 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 82) (u := 179) support82 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 83) (u := 179) support83 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 84) (u := 179) support84 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 85) (u := 179) support85 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 86) (u := 179) support86 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 87) (u := 179) support87 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 88) (u := 179) support88 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 89) (u := 179) support89 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 90) (u := 179) support90 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 91) (u := 179) support91 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 92) (u := 179) support92 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 93) (u := 179) support93 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 94) (u := 179) support94 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 95) (u := 179) support95 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 96) (u := 179) support96 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 97) (u := 179) support97 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 98) (u := 179) support98 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 99) (u := 179) support99 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 100) (u := 179) support100 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 101) (u := 179) support101 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 102) (u := 179) support102 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 103) (u := 179) support103 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 104) (u := 179) support104 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 105) (u := 179) support105 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 106) (u := 179) support106 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 107) (u := 179) support107 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 108) (u := 179) support108 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 109) (u := 179) support109 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 110) (u := 179) support110 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 111) (u := 179) support111 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 112) (u := 179) support112 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 113) (u := 179) support113 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 114) (u := 179) support114 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 115) (u := 179) support115 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 116) (u := 179) support116 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 117) (u := 179) support117 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 118) (u := 179) support118 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 119) (u := 179) support119 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 120) (u := 179) support120 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 121) (u := 179) support121 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 122) (u := 179) support122 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 123) (u := 179) support123 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 124) (u := 179) support124 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 125) (u := 179) support125 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 126) (u := 179) support126 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 127) (u := 179) support127 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 128) (u := 179) support128 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 129) (u := 179) support129 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 130) (u := 179) support130 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 131) (u := 179) support131 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 132) (u := 179) support132 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 133) (u := 179) support133 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 134) (u := 179) support134 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 135) (u := 179) support135 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 136) (u := 179) support136 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 137) (u := 179) support137 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 138) (u := 179) support138 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 139) (u := 179) support139 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 140) (u := 179) support140 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 141) (u := 179) support141 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 142) (u := 179) support142 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 143) (u := 179) support143 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 144) (u := 179) support144 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 145) (u := 179) support145 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 146) (u := 179) support146 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 147) (u := 179) support147 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 148) (u := 179) support148 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 149) (u := 179) support149 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 150) (u := 179) support150 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 151) (u := 179) support151 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 152) (u := 179) support152 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 153) (u := 179) support153 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 154) (u := 179) support154 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 155) (u := 179) support155 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 156) (u := 179) support156 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 157) (u := 179) support157 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 158) (u := 179) support158 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 159) (u := 179) support159 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 160) (u := 179) support160 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 161) (u := 179) support161 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 162) (u := 179) support162 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 163) (u := 179) support163 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 164) (u := 179) support164 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 165) (u := 179) support165 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 166) (u := 179) support166 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 167) (u := 179) support167 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 168) (u := 179) support168 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 169) (u := 179) support169 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 170) (u := 179) support170 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 171) (u := 179) support171 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 172) (u := 179) support172 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 173) (u := 179) support173 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 174) (u := 179) support174 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 175) (u := 179) support175 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 176) (u := 179) support176 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 177) (u := 179) support177 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 178) (u := 179) support178 ?_
  refine closedNext (P := (fun s => ∀ k, 0 ≤ k → k ≤ s - 20 → ValidSelect select → GoodRow s k)) (l := 179) (u := 179) support179 ?_
  intro i h₁ h₂
  omega
theorem covered179 : Covered := by
  intro s k lo hi
  exact allRowsValid s (by omega) hi k (by omega) (by omega) valid
#print axioms covered179

end Erdos151.Cap21.Replay
