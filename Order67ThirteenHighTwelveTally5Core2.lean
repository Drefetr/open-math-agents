import Order67ThirteenHighTwelveTally5Core2Part000
import Order67ThirteenHighTwelveTally5Core2Part001
import Order67ThirteenHighTwelveTally5Core2Part002
import Order67ThirteenHighTwelveTally5Core2Part003
import Order67ThirteenHighTwelveTally5Core2Part004

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_2_node20 : tallyRows 5 13123584 tally_5_2_found tally_5_2_menu 5 0 2 0 ⟨0,0,0,0,0⟩ [0,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_2_node0
    · exact tally_5_2_node1
    · exact tally_5_2_node2
    · exact tally_5_2_node3
    · exact tally_5_2_node4
    · exact tally_5_2_node5
    · exact tally_5_2_node6
    · exact tally_5_2_node7
    · exact tally_5_2_node8
    · exact tally_5_2_node9
    · exact tally_5_2_node10
    · exact tally_5_2_node11
    · exact tally_5_2_node12
    · exact tally_5_2_node13
    · exact tally_5_2_node14
    · exact tally_5_2_node15
    · exact tally_5_2_node16
    · exact tally_5_2_node17
    · exact tally_5_2_node18
    · exact tally_5_2_node19
theorem tally_5_2_node40 : tallyRows 5 13123584 tally_5_2_found tally_5_2_menu 6 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_2_node20
    · exact tally_5_2_node21
    · exact tally_5_2_node22
    · exact tally_5_2_node23
    · exact tally_5_2_node24
    · exact tally_5_2_node25
    · exact tally_5_2_node26
    · exact tally_5_2_node27
    · exact tally_5_2_node28
    · exact tally_5_2_node29
    · exact tally_5_2_node30
    · exact tally_5_2_node31
    · exact tally_5_2_node32
    · exact tally_5_2_node33
    · exact tally_5_2_node34
    · exact tally_5_2_node35
    · exact tally_5_2_node36
    · exact tally_5_2_node37
    · exact tally_5_2_node38
    · exact tally_5_2_node39
theorem tally_5_2_node60 : tallyRows 5 13123584 tally_5_2_found tally_5_2_menu 6 1 2 1 ⟨1,0,0,0,0⟩ [1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_2_node41
    · exact tally_5_2_node42
    · exact tally_5_2_node43
    · exact tally_5_2_node44
    · exact tally_5_2_node45
    · exact tally_5_2_node46
    · exact tally_5_2_node47
    · exact tally_5_2_node48
    · exact tally_5_2_node49
    · exact tally_5_2_node50
    · exact tally_5_2_node51
    · exact tally_5_2_node52
    · exact tally_5_2_node53
    · exact tally_5_2_node54
    · exact tally_5_2_node55
    · exact tally_5_2_node56
    · exact tally_5_2_node57
    · exact tally_5_2_node58
    · exact tally_5_2_node59
theorem tally_5_2_node79 : tallyRows 5 13123584 tally_5_2_found tally_5_2_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_2_node40
    · exact tally_5_2_node60
    · exact tally_5_2_node61
    · exact tally_5_2_node62
    · exact tally_5_2_node63
    · exact tally_5_2_node64
    · exact tally_5_2_node65
    · exact tally_5_2_node66
    · exact tally_5_2_node67
    · exact tally_5_2_node68
    · exact tally_5_2_node69
    · exact tally_5_2_node70
    · exact tally_5_2_node71
    · exact tally_5_2_node72
    · exact tally_5_2_node73
    · exact tally_5_2_node74
    · exact tally_5_2_node75
    · exact tally_5_2_node76
    · exact tally_5_2_node77
    · exact tally_5_2_node78
theorem tally_5_2_node99 : tallyRows 5 13123584 tally_5_2_found tally_5_2_menu 6 1 2 2 ⟨2,0,0,0,0⟩ [1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_2_node80
    · exact tally_5_2_node81
    · exact tally_5_2_node82
    · exact tally_5_2_node83
    · exact tally_5_2_node84
    · exact tally_5_2_node85
    · exact tally_5_2_node86
    · exact tally_5_2_node87
    · exact tally_5_2_node88
    · exact tally_5_2_node89
    · exact tally_5_2_node90
    · exact tally_5_2_node91
    · exact tally_5_2_node92
    · exact tally_5_2_node93
    · exact tally_5_2_node94
    · exact tally_5_2_node95
    · exact tally_5_2_node96
    · exact tally_5_2_node97
    · exact tally_5_2_node98
theorem tally_5_2_node118 : tallyRows 5 13123584 tally_5_2_found tally_5_2_menu 7 1 2 1 ⟨1,0,0,0,0⟩ [1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_2_node99
    · exact tally_5_2_node100
    · exact tally_5_2_node101
    · exact tally_5_2_node102
    · exact tally_5_2_node103
    · exact tally_5_2_node104
    · exact tally_5_2_node105
    · exact tally_5_2_node106
    · exact tally_5_2_node107
    · exact tally_5_2_node108
    · exact tally_5_2_node109
    · exact tally_5_2_node110
    · exact tally_5_2_node111
    · exact tally_5_2_node112
    · exact tally_5_2_node113
    · exact tally_5_2_node114
    · exact tally_5_2_node115
    · exact tally_5_2_node116
    · exact tally_5_2_node117
theorem tally_5_2_node137 : tallyRows 5 13123584 tally_5_2_found tally_5_2_menu 7 2 2 1 ⟨0,1,0,0,0⟩ [2] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_2_node119
    · exact tally_5_2_node120
    · exact tally_5_2_node121
    · exact tally_5_2_node122
    · exact tally_5_2_node123
    · exact tally_5_2_node124
    · exact tally_5_2_node125
    · exact tally_5_2_node126
    · exact tally_5_2_node127
    · exact tally_5_2_node128
    · exact tally_5_2_node129
    · exact tally_5_2_node130
    · exact tally_5_2_node131
    · exact tally_5_2_node132
    · exact tally_5_2_node133
    · exact tally_5_2_node134
    · exact tally_5_2_node135
    · exact tally_5_2_node136
theorem tally_5_2_node155 : tallyRows 5 13123584 tally_5_2_found tally_5_2_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_2_node79
    · exact tally_5_2_node118
    · exact tally_5_2_node137
    · exact tally_5_2_node138
    · exact tally_5_2_node139
    · exact tally_5_2_node140
    · exact tally_5_2_node141
    · exact tally_5_2_node142
    · exact tally_5_2_node143
    · exact tally_5_2_node144
    · exact tally_5_2_node145
    · exact tally_5_2_node146
    · exact tally_5_2_node147
    · exact tally_5_2_node148
    · exact tally_5_2_node149
    · exact tally_5_2_node150
    · exact tally_5_2_node151
    · exact tally_5_2_node152
    · exact tally_5_2_node153
    · exact tally_5_2_node154
theorem tally_5_2_covered {rows : List Nat} (h : CandidateRows 5 13123584 rows) :
    ∃ p, packedCutCheck 5 13123584 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_2_menu_complete tally_5_2_node155 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_2_checked _ _ hp⟩
#print axioms tally_5_2_covered
end Erdos151.Order67.RankTwelveSupport
