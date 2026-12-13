import Order67ThirteenHighTwelveTally5Core1Part000
import Order67ThirteenHighTwelveTally5Core1Part001
import Order67ThirteenHighTwelveTally5Core1Part002
import Order67ThirteenHighTwelveTally5Core1Part003
import Order67ThirteenHighTwelveTally5Core1Part004
import Order67ThirteenHighTwelveTally5Core1Part005

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_1_node24 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 5 0 2 0 ⟨0,0,0,0,0⟩ [0,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node0
    · exact tally_5_1_node1
    · exact tally_5_1_node2
    · exact tally_5_1_node3
    · exact tally_5_1_node4
    · exact tally_5_1_node5
    · exact tally_5_1_node6
    · exact tally_5_1_node7
    · exact tally_5_1_node8
    · exact tally_5_1_node9
    · exact tally_5_1_node10
    · exact tally_5_1_node11
    · exact tally_5_1_node12
    · exact tally_5_1_node13
    · exact tally_5_1_node14
    · exact tally_5_1_node15
    · exact tally_5_1_node16
    · exact tally_5_1_node17
    · exact tally_5_1_node18
    · exact tally_5_1_node19
    · exact tally_5_1_node20
    · exact tally_5_1_node21
    · exact tally_5_1_node22
    · exact tally_5_1_node23
theorem tally_5_1_node48 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 5 1 2 1 ⟨1,0,0,0,0⟩ [1,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node25
    · exact tally_5_1_node26
    · exact tally_5_1_node27
    · exact tally_5_1_node28
    · exact tally_5_1_node29
    · exact tally_5_1_node30
    · exact tally_5_1_node31
    · exact tally_5_1_node32
    · exact tally_5_1_node33
    · exact tally_5_1_node34
    · exact tally_5_1_node35
    · exact tally_5_1_node36
    · exact tally_5_1_node37
    · exact tally_5_1_node38
    · exact tally_5_1_node39
    · exact tally_5_1_node40
    · exact tally_5_1_node41
    · exact tally_5_1_node42
    · exact tally_5_1_node43
    · exact tally_5_1_node44
    · exact tally_5_1_node45
    · exact tally_5_1_node46
    · exact tally_5_1_node47
theorem tally_5_1_node71 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 6 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node24
    · exact tally_5_1_node48
    · exact tally_5_1_node49
    · exact tally_5_1_node50
    · exact tally_5_1_node51
    · exact tally_5_1_node52
    · exact tally_5_1_node53
    · exact tally_5_1_node54
    · exact tally_5_1_node55
    · exact tally_5_1_node56
    · exact tally_5_1_node57
    · exact tally_5_1_node58
    · exact tally_5_1_node59
    · exact tally_5_1_node60
    · exact tally_5_1_node61
    · exact tally_5_1_node62
    · exact tally_5_1_node63
    · exact tally_5_1_node64
    · exact tally_5_1_node65
    · exact tally_5_1_node66
    · exact tally_5_1_node67
    · exact tally_5_1_node68
    · exact tally_5_1_node69
    · exact tally_5_1_node70
theorem tally_5_1_node95 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 5 1 2 2 ⟨2,0,0,0,0⟩ [1,1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node72
    · exact tally_5_1_node73
    · exact tally_5_1_node74
    · exact tally_5_1_node75
    · exact tally_5_1_node76
    · exact tally_5_1_node77
    · exact tally_5_1_node78
    · exact tally_5_1_node79
    · exact tally_5_1_node80
    · exact tally_5_1_node81
    · exact tally_5_1_node82
    · exact tally_5_1_node83
    · exact tally_5_1_node84
    · exact tally_5_1_node85
    · exact tally_5_1_node86
    · exact tally_5_1_node87
    · exact tally_5_1_node88
    · exact tally_5_1_node89
    · exact tally_5_1_node90
    · exact tally_5_1_node91
    · exact tally_5_1_node92
    · exact tally_5_1_node93
    · exact tally_5_1_node94
theorem tally_5_1_node118 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 6 1 2 1 ⟨1,0,0,0,0⟩ [1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node95
    · exact tally_5_1_node96
    · exact tally_5_1_node97
    · exact tally_5_1_node98
    · exact tally_5_1_node99
    · exact tally_5_1_node100
    · exact tally_5_1_node101
    · exact tally_5_1_node102
    · exact tally_5_1_node103
    · exact tally_5_1_node104
    · exact tally_5_1_node105
    · exact tally_5_1_node106
    · exact tally_5_1_node107
    · exact tally_5_1_node108
    · exact tally_5_1_node109
    · exact tally_5_1_node110
    · exact tally_5_1_node111
    · exact tally_5_1_node112
    · exact tally_5_1_node113
    · exact tally_5_1_node114
    · exact tally_5_1_node115
    · exact tally_5_1_node116
    · exact tally_5_1_node117
theorem tally_5_1_node141 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 6 2 2 1 ⟨0,1,0,0,0⟩ [2,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node119
    · exact tally_5_1_node120
    · exact tally_5_1_node121
    · exact tally_5_1_node122
    · exact tally_5_1_node123
    · exact tally_5_1_node124
    · exact tally_5_1_node125
    · exact tally_5_1_node126
    · exact tally_5_1_node127
    · exact tally_5_1_node128
    · exact tally_5_1_node129
    · exact tally_5_1_node130
    · exact tally_5_1_node131
    · exact tally_5_1_node132
    · exact tally_5_1_node133
    · exact tally_5_1_node134
    · exact tally_5_1_node135
    · exact tally_5_1_node136
    · exact tally_5_1_node137
    · exact tally_5_1_node138
    · exact tally_5_1_node139
    · exact tally_5_1_node140
theorem tally_5_1_node163 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node71
    · exact tally_5_1_node118
    · exact tally_5_1_node141
    · exact tally_5_1_node142
    · exact tally_5_1_node143
    · exact tally_5_1_node144
    · exact tally_5_1_node145
    · exact tally_5_1_node146
    · exact tally_5_1_node147
    · exact tally_5_1_node148
    · exact tally_5_1_node149
    · exact tally_5_1_node150
    · exact tally_5_1_node151
    · exact tally_5_1_node152
    · exact tally_5_1_node153
    · exact tally_5_1_node154
    · exact tally_5_1_node155
    · exact tally_5_1_node156
    · exact tally_5_1_node157
    · exact tally_5_1_node158
    · exact tally_5_1_node159
    · exact tally_5_1_node160
    · exact tally_5_1_node161
    · exact tally_5_1_node162
theorem tally_5_1_node187 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 5 1 2 3 ⟨3,0,0,0,0⟩ [1,1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node164
    · exact tally_5_1_node165
    · exact tally_5_1_node166
    · exact tally_5_1_node167
    · exact tally_5_1_node168
    · exact tally_5_1_node169
    · exact tally_5_1_node170
    · exact tally_5_1_node171
    · exact tally_5_1_node172
    · exact tally_5_1_node173
    · exact tally_5_1_node174
    · exact tally_5_1_node175
    · exact tally_5_1_node176
    · exact tally_5_1_node177
    · exact tally_5_1_node178
    · exact tally_5_1_node179
    · exact tally_5_1_node180
    · exact tally_5_1_node181
    · exact tally_5_1_node182
    · exact tally_5_1_node183
    · exact tally_5_1_node184
    · exact tally_5_1_node185
    · exact tally_5_1_node186
theorem tally_5_1_node210 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 6 1 2 2 ⟨2,0,0,0,0⟩ [1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node187
    · exact tally_5_1_node188
    · exact tally_5_1_node189
    · exact tally_5_1_node190
    · exact tally_5_1_node191
    · exact tally_5_1_node192
    · exact tally_5_1_node193
    · exact tally_5_1_node194
    · exact tally_5_1_node195
    · exact tally_5_1_node196
    · exact tally_5_1_node197
    · exact tally_5_1_node198
    · exact tally_5_1_node199
    · exact tally_5_1_node200
    · exact tally_5_1_node201
    · exact tally_5_1_node202
    · exact tally_5_1_node203
    · exact tally_5_1_node204
    · exact tally_5_1_node205
    · exact tally_5_1_node206
    · exact tally_5_1_node207
    · exact tally_5_1_node208
    · exact tally_5_1_node209
theorem tally_5_1_node233 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 6 2 2 2 ⟨1,1,0,0,0⟩ [2,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node211
    · exact tally_5_1_node212
    · exact tally_5_1_node213
    · exact tally_5_1_node214
    · exact tally_5_1_node215
    · exact tally_5_1_node216
    · exact tally_5_1_node217
    · exact tally_5_1_node218
    · exact tally_5_1_node219
    · exact tally_5_1_node220
    · exact tally_5_1_node221
    · exact tally_5_1_node222
    · exact tally_5_1_node223
    · exact tally_5_1_node224
    · exact tally_5_1_node225
    · exact tally_5_1_node226
    · exact tally_5_1_node227
    · exact tally_5_1_node228
    · exact tally_5_1_node229
    · exact tally_5_1_node230
    · exact tally_5_1_node231
    · exact tally_5_1_node232
theorem tally_5_1_node255 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 7 1 2 1 ⟨1,0,0,0,0⟩ [1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node210
    · exact tally_5_1_node233
    · exact tally_5_1_node234
    · exact tally_5_1_node235
    · exact tally_5_1_node236
    · exact tally_5_1_node237
    · exact tally_5_1_node238
    · exact tally_5_1_node239
    · exact tally_5_1_node240
    · exact tally_5_1_node241
    · exact tally_5_1_node242
    · exact tally_5_1_node243
    · exact tally_5_1_node244
    · exact tally_5_1_node245
    · exact tally_5_1_node246
    · exact tally_5_1_node247
    · exact tally_5_1_node248
    · exact tally_5_1_node249
    · exact tally_5_1_node250
    · exact tally_5_1_node251
    · exact tally_5_1_node252
    · exact tally_5_1_node253
    · exact tally_5_1_node254
theorem tally_5_1_node278 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 6 2 2 2 ⟨0,2,0,0,0⟩ [2,2] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node256
    · exact tally_5_1_node257
    · exact tally_5_1_node258
    · exact tally_5_1_node259
    · exact tally_5_1_node260
    · exact tally_5_1_node261
    · exact tally_5_1_node262
    · exact tally_5_1_node263
    · exact tally_5_1_node264
    · exact tally_5_1_node265
    · exact tally_5_1_node266
    · exact tally_5_1_node267
    · exact tally_5_1_node268
    · exact tally_5_1_node269
    · exact tally_5_1_node270
    · exact tally_5_1_node271
    · exact tally_5_1_node272
    · exact tally_5_1_node273
    · exact tally_5_1_node274
    · exact tally_5_1_node275
    · exact tally_5_1_node276
    · exact tally_5_1_node277
theorem tally_5_1_node300 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 7 2 2 1 ⟨0,1,0,0,0⟩ [2] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node278
    · exact tally_5_1_node279
    · exact tally_5_1_node280
    · exact tally_5_1_node281
    · exact tally_5_1_node282
    · exact tally_5_1_node283
    · exact tally_5_1_node284
    · exact tally_5_1_node285
    · exact tally_5_1_node286
    · exact tally_5_1_node287
    · exact tally_5_1_node288
    · exact tally_5_1_node289
    · exact tally_5_1_node290
    · exact tally_5_1_node291
    · exact tally_5_1_node292
    · exact tally_5_1_node293
    · exact tally_5_1_node294
    · exact tally_5_1_node295
    · exact tally_5_1_node296
    · exact tally_5_1_node297
    · exact tally_5_1_node298
    · exact tally_5_1_node299
theorem tally_5_1_node322 : tallyRows 5 8912896 tally_5_1_found tally_5_1_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩,⟨22,1,0,⟨0,1,1,0,1⟩⟩,⟨23,2,0,⟨1,1,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_1_node163
    · exact tally_5_1_node255
    · exact tally_5_1_node300
    · exact tally_5_1_node301
    · exact tally_5_1_node302
    · exact tally_5_1_node303
    · exact tally_5_1_node304
    · exact tally_5_1_node305
    · exact tally_5_1_node306
    · exact tally_5_1_node307
    · exact tally_5_1_node308
    · exact tally_5_1_node309
    · exact tally_5_1_node310
    · exact tally_5_1_node311
    · exact tally_5_1_node312
    · exact tally_5_1_node313
    · exact tally_5_1_node314
    · exact tally_5_1_node315
    · exact tally_5_1_node316
    · exact tally_5_1_node317
    · exact tally_5_1_node318
    · exact tally_5_1_node319
    · exact tally_5_1_node320
    · exact tally_5_1_node321
theorem tally_5_1_covered {rows : List Nat} (h : CandidateRows 5 8912896 rows) :
    ∃ p, packedCutCheck 5 8912896 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_1_menu_complete tally_5_1_node322 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_1_checked _ _ hp⟩
#print axioms tally_5_1_covered
end Erdos151.Order67.RankTwelveSupport
