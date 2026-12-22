import Order67ThirteenHighTwelveTally5Core3Part000
import Order67ThirteenHighTwelveTally5Core3Part001
import Order67ThirteenHighTwelveTally5Core3Part002
import Order67ThirteenHighTwelveTally5Core3Part003
import Order67ThirteenHighTwelveTally5Core3Part004
import Order67ThirteenHighTwelveTally5Core3Part005
import Order67ThirteenHighTwelveTally5Core3Part006
import Order67ThirteenHighTwelveTally5Core3Part007
import Order67ThirteenHighTwelveTally5Core3Part008
import Order67ThirteenHighTwelveTally5Core3Part009
import Order67ThirteenHighTwelveTally5Core3Part010
import Order67ThirteenHighTwelveTally5Core3Part011
import Order67ThirteenHighTwelveTally5Core3Part012
import Order67ThirteenHighTwelveTally5Core3Part013
import Order67ThirteenHighTwelveTally5Core3Part014
import Order67ThirteenHighTwelveTally5Core3Part015
import Order67ThirteenHighTwelveTally5Core3Part016
import Order67ThirteenHighTwelveTally5Core3Part017
import Order67ThirteenHighTwelveTally5Core3Part018
import Order67ThirteenHighTwelveTally5Core3Part019
import Order67ThirteenHighTwelveTally5Core3Part020
import Order67ThirteenHighTwelveTally5Core3Part021
import Order67ThirteenHighTwelveTally5Core3Part022
import Order67ThirteenHighTwelveTally5Core3Part023
import Order67ThirteenHighTwelveTally5Core3Part024
import Order67ThirteenHighTwelveTally5Core3Part025
import Order67ThirteenHighTwelveTally5Core3Part026
import Order67ThirteenHighTwelveTally5Core3Part027
import Order67ThirteenHighTwelveTally5Core3Part028

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_3_node18 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 1 2 1 ⟨1,0,0,0,0⟩ [1,0,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node1
    · exact tally_5_3_node2
    · exact tally_5_3_node3
    · exact tally_5_3_node4
    · exact tally_5_3_node5
    · exact tally_5_3_node6
    · exact tally_5_3_node7
    · exact tally_5_3_node8
    · exact tally_5_3_node9
    · exact tally_5_3_node10
    · exact tally_5_3_node11
    · exact tally_5_3_node12
    · exact tally_5_3_node13
    · exact tally_5_3_node14
    · exact tally_5_3_node15
    · exact tally_5_3_node16
    · exact tally_5_3_node17
theorem tally_5_3_node35 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 1 ⟨0,1,0,0,0⟩ [2,0,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node19
    · exact tally_5_3_node20
    · exact tally_5_3_node21
    · exact tally_5_3_node22
    · exact tally_5_3_node23
    · exact tally_5_3_node24
    · exact tally_5_3_node25
    · exact tally_5_3_node26
    · exact tally_5_3_node27
    · exact tally_5_3_node28
    · exact tally_5_3_node29
    · exact tally_5_3_node30
    · exact tally_5_3_node31
    · exact tally_5_3_node32
    · exact tally_5_3_node33
    · exact tally_5_3_node34
theorem tally_5_3_node51 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 0 2 0 ⟨0,0,0,0,0⟩ [0,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node0
    · exact tally_5_3_node18
    · exact tally_5_3_node35
    · exact tally_5_3_node36
    · exact tally_5_3_node37
    · exact tally_5_3_node38
    · exact tally_5_3_node39
    · exact tally_5_3_node40
    · exact tally_5_3_node41
    · exact tally_5_3_node42
    · exact tally_5_3_node43
    · exact tally_5_3_node44
    · exact tally_5_3_node45
    · exact tally_5_3_node46
    · exact tally_5_3_node47
    · exact tally_5_3_node48
    · exact tally_5_3_node49
    · exact tally_5_3_node50
theorem tally_5_3_node69 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 1 2 2 ⟨2,0,0,0,0⟩ [1,1,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node52
    · exact tally_5_3_node53
    · exact tally_5_3_node54
    · exact tally_5_3_node55
    · exact tally_5_3_node56
    · exact tally_5_3_node57
    · exact tally_5_3_node58
    · exact tally_5_3_node59
    · exact tally_5_3_node60
    · exact tally_5_3_node61
    · exact tally_5_3_node62
    · exact tally_5_3_node63
    · exact tally_5_3_node64
    · exact tally_5_3_node65
    · exact tally_5_3_node66
    · exact tally_5_3_node67
    · exact tally_5_3_node68
theorem tally_5_3_node86 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 2 ⟨1,1,0,0,0⟩ [2,1,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node70
    · exact tally_5_3_node71
    · exact tally_5_3_node72
    · exact tally_5_3_node73
    · exact tally_5_3_node74
    · exact tally_5_3_node75
    · exact tally_5_3_node76
    · exact tally_5_3_node77
    · exact tally_5_3_node78
    · exact tally_5_3_node79
    · exact tally_5_3_node80
    · exact tally_5_3_node81
    · exact tally_5_3_node82
    · exact tally_5_3_node83
    · exact tally_5_3_node84
    · exact tally_5_3_node85
theorem tally_5_3_node102 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 1 2 1 ⟨1,0,0,0,0⟩ [1,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node69
    · exact tally_5_3_node86
    · exact tally_5_3_node87
    · exact tally_5_3_node88
    · exact tally_5_3_node89
    · exact tally_5_3_node90
    · exact tally_5_3_node91
    · exact tally_5_3_node92
    · exact tally_5_3_node93
    · exact tally_5_3_node94
    · exact tally_5_3_node95
    · exact tally_5_3_node96
    · exact tally_5_3_node97
    · exact tally_5_3_node98
    · exact tally_5_3_node99
    · exact tally_5_3_node100
    · exact tally_5_3_node101
theorem tally_5_3_node119 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 2 ⟨0,2,0,0,0⟩ [2,2,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node103
    · exact tally_5_3_node104
    · exact tally_5_3_node105
    · exact tally_5_3_node106
    · exact tally_5_3_node107
    · exact tally_5_3_node108
    · exact tally_5_3_node109
    · exact tally_5_3_node110
    · exact tally_5_3_node111
    · exact tally_5_3_node112
    · exact tally_5_3_node113
    · exact tally_5_3_node114
    · exact tally_5_3_node115
    · exact tally_5_3_node116
    · exact tally_5_3_node117
    · exact tally_5_3_node118
theorem tally_5_3_node135 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 2 2 1 ⟨0,1,0,0,0⟩ [2,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node119
    · exact tally_5_3_node120
    · exact tally_5_3_node121
    · exact tally_5_3_node122
    · exact tally_5_3_node123
    · exact tally_5_3_node124
    · exact tally_5_3_node125
    · exact tally_5_3_node126
    · exact tally_5_3_node127
    · exact tally_5_3_node128
    · exact tally_5_3_node129
    · exact tally_5_3_node130
    · exact tally_5_3_node131
    · exact tally_5_3_node132
    · exact tally_5_3_node133
    · exact tally_5_3_node134
theorem tally_5_3_node151 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node51
    · exact tally_5_3_node102
    · exact tally_5_3_node135
    · exact tally_5_3_node136
    · exact tally_5_3_node137
    · exact tally_5_3_node138
    · exact tally_5_3_node139
    · exact tally_5_3_node140
    · exact tally_5_3_node141
    · exact tally_5_3_node142
    · exact tally_5_3_node143
    · exact tally_5_3_node144
    · exact tally_5_3_node145
    · exact tally_5_3_node146
    · exact tally_5_3_node147
    · exact tally_5_3_node148
    · exact tally_5_3_node149
    · exact tally_5_3_node150
theorem tally_5_3_node169 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 1 2 3 ⟨3,0,0,0,0⟩ [1,1,1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node152
    · exact tally_5_3_node153
    · exact tally_5_3_node154
    · exact tally_5_3_node155
    · exact tally_5_3_node156
    · exact tally_5_3_node157
    · exact tally_5_3_node158
    · exact tally_5_3_node159
    · exact tally_5_3_node160
    · exact tally_5_3_node161
    · exact tally_5_3_node162
    · exact tally_5_3_node163
    · exact tally_5_3_node164
    · exact tally_5_3_node165
    · exact tally_5_3_node166
    · exact tally_5_3_node167
    · exact tally_5_3_node168
theorem tally_5_3_node186 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 3 ⟨2,1,0,0,0⟩ [2,1,1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node170
    · exact tally_5_3_node171
    · exact tally_5_3_node172
    · exact tally_5_3_node173
    · exact tally_5_3_node174
    · exact tally_5_3_node175
    · exact tally_5_3_node176
    · exact tally_5_3_node177
    · exact tally_5_3_node178
    · exact tally_5_3_node179
    · exact tally_5_3_node180
    · exact tally_5_3_node181
    · exact tally_5_3_node182
    · exact tally_5_3_node183
    · exact tally_5_3_node184
    · exact tally_5_3_node185
theorem tally_5_3_node202 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 1 2 2 ⟨2,0,0,0,0⟩ [1,1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node169
    · exact tally_5_3_node186
    · exact tally_5_3_node187
    · exact tally_5_3_node188
    · exact tally_5_3_node189
    · exact tally_5_3_node190
    · exact tally_5_3_node191
    · exact tally_5_3_node192
    · exact tally_5_3_node193
    · exact tally_5_3_node194
    · exact tally_5_3_node195
    · exact tally_5_3_node196
    · exact tally_5_3_node197
    · exact tally_5_3_node198
    · exact tally_5_3_node199
    · exact tally_5_3_node200
    · exact tally_5_3_node201
theorem tally_5_3_node219 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 3 ⟨1,2,0,0,0⟩ [2,2,1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node203
    · exact tally_5_3_node204
    · exact tally_5_3_node205
    · exact tally_5_3_node206
    · exact tally_5_3_node207
    · exact tally_5_3_node208
    · exact tally_5_3_node209
    · exact tally_5_3_node210
    · exact tally_5_3_node211
    · exact tally_5_3_node212
    · exact tally_5_3_node213
    · exact tally_5_3_node214
    · exact tally_5_3_node215
    · exact tally_5_3_node216
    · exact tally_5_3_node217
    · exact tally_5_3_node218
theorem tally_5_3_node235 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 2 2 2 ⟨1,1,0,0,0⟩ [2,1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node219
    · exact tally_5_3_node220
    · exact tally_5_3_node221
    · exact tally_5_3_node222
    · exact tally_5_3_node223
    · exact tally_5_3_node224
    · exact tally_5_3_node225
    · exact tally_5_3_node226
    · exact tally_5_3_node227
    · exact tally_5_3_node228
    · exact tally_5_3_node229
    · exact tally_5_3_node230
    · exact tally_5_3_node231
    · exact tally_5_3_node232
    · exact tally_5_3_node233
    · exact tally_5_3_node234
theorem tally_5_3_node251 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 1 2 1 ⟨1,0,0,0,0⟩ [1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node202
    · exact tally_5_3_node235
    · exact tally_5_3_node236
    · exact tally_5_3_node237
    · exact tally_5_3_node238
    · exact tally_5_3_node239
    · exact tally_5_3_node240
    · exact tally_5_3_node241
    · exact tally_5_3_node242
    · exact tally_5_3_node243
    · exact tally_5_3_node244
    · exact tally_5_3_node245
    · exact tally_5_3_node246
    · exact tally_5_3_node247
    · exact tally_5_3_node248
    · exact tally_5_3_node249
    · exact tally_5_3_node250
theorem tally_5_3_node268 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 3 ⟨0,3,0,0,0⟩ [2,2,2,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node252
    · exact tally_5_3_node253
    · exact tally_5_3_node254
    · exact tally_5_3_node255
    · exact tally_5_3_node256
    · exact tally_5_3_node257
    · exact tally_5_3_node258
    · exact tally_5_3_node259
    · exact tally_5_3_node260
    · exact tally_5_3_node261
    · exact tally_5_3_node262
    · exact tally_5_3_node263
    · exact tally_5_3_node264
    · exact tally_5_3_node265
    · exact tally_5_3_node266
    · exact tally_5_3_node267
theorem tally_5_3_node284 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 2 2 2 ⟨0,2,0,0,0⟩ [2,2,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node268
    · exact tally_5_3_node269
    · exact tally_5_3_node270
    · exact tally_5_3_node271
    · exact tally_5_3_node272
    · exact tally_5_3_node273
    · exact tally_5_3_node274
    · exact tally_5_3_node275
    · exact tally_5_3_node276
    · exact tally_5_3_node277
    · exact tally_5_3_node278
    · exact tally_5_3_node279
    · exact tally_5_3_node280
    · exact tally_5_3_node281
    · exact tally_5_3_node282
    · exact tally_5_3_node283
theorem tally_5_3_node300 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 2 2 1 ⟨0,1,0,0,0⟩ [2,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node284
    · exact tally_5_3_node285
    · exact tally_5_3_node286
    · exact tally_5_3_node287
    · exact tally_5_3_node288
    · exact tally_5_3_node289
    · exact tally_5_3_node290
    · exact tally_5_3_node291
    · exact tally_5_3_node292
    · exact tally_5_3_node293
    · exact tally_5_3_node294
    · exact tally_5_3_node295
    · exact tally_5_3_node296
    · exact tally_5_3_node297
    · exact tally_5_3_node298
    · exact tally_5_3_node299
theorem tally_5_3_node316 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 4 2 1 ⟨0,0,1,0,0⟩ [4,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node302
    · exact tally_5_3_node303
    · exact tally_5_3_node304
    · exact tally_5_3_node305
    · exact tally_5_3_node306
    · exact tally_5_3_node307
    · exact tally_5_3_node308
    · exact tally_5_3_node309
    · exact tally_5_3_node310
    · exact tally_5_3_node311
    · exact tally_5_3_node312
    · exact tally_5_3_node313
    · exact tally_5_3_node314
    · exact tally_5_3_node315
theorem tally_5_3_node330 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node151
    · exact tally_5_3_node251
    · exact tally_5_3_node300
    · exact tally_5_3_node301
    · exact tally_5_3_node316
    · exact tally_5_3_node317
    · exact tally_5_3_node318
    · exact tally_5_3_node319
    · exact tally_5_3_node320
    · exact tally_5_3_node321
    · exact tally_5_3_node322
    · exact tally_5_3_node323
    · exact tally_5_3_node324
    · exact tally_5_3_node325
    · exact tally_5_3_node326
    · exact tally_5_3_node327
    · exact tally_5_3_node328
    · exact tally_5_3_node329
theorem tally_5_3_node348 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 1 2 4 ⟨4,0,0,0,0⟩ [1,1,1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node331
    · exact tally_5_3_node332
    · exact tally_5_3_node333
    · exact tally_5_3_node334
    · exact tally_5_3_node335
    · exact tally_5_3_node336
    · exact tally_5_3_node337
    · exact tally_5_3_node338
    · exact tally_5_3_node339
    · exact tally_5_3_node340
    · exact tally_5_3_node341
    · exact tally_5_3_node342
    · exact tally_5_3_node343
    · exact tally_5_3_node344
    · exact tally_5_3_node345
    · exact tally_5_3_node346
    · exact tally_5_3_node347
theorem tally_5_3_node365 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 4 ⟨3,1,0,0,0⟩ [2,1,1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node349
    · exact tally_5_3_node350
    · exact tally_5_3_node351
    · exact tally_5_3_node352
    · exact tally_5_3_node353
    · exact tally_5_3_node354
    · exact tally_5_3_node355
    · exact tally_5_3_node356
    · exact tally_5_3_node357
    · exact tally_5_3_node358
    · exact tally_5_3_node359
    · exact tally_5_3_node360
    · exact tally_5_3_node361
    · exact tally_5_3_node362
    · exact tally_5_3_node363
    · exact tally_5_3_node364
theorem tally_5_3_node381 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 1 2 3 ⟨3,0,0,0,0⟩ [1,1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node348
    · exact tally_5_3_node365
    · exact tally_5_3_node366
    · exact tally_5_3_node367
    · exact tally_5_3_node368
    · exact tally_5_3_node369
    · exact tally_5_3_node370
    · exact tally_5_3_node371
    · exact tally_5_3_node372
    · exact tally_5_3_node373
    · exact tally_5_3_node374
    · exact tally_5_3_node375
    · exact tally_5_3_node376
    · exact tally_5_3_node377
    · exact tally_5_3_node378
    · exact tally_5_3_node379
    · exact tally_5_3_node380
theorem tally_5_3_node398 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 4 ⟨2,2,0,0,0⟩ [2,2,1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node382
    · exact tally_5_3_node383
    · exact tally_5_3_node384
    · exact tally_5_3_node385
    · exact tally_5_3_node386
    · exact tally_5_3_node387
    · exact tally_5_3_node388
    · exact tally_5_3_node389
    · exact tally_5_3_node390
    · exact tally_5_3_node391
    · exact tally_5_3_node392
    · exact tally_5_3_node393
    · exact tally_5_3_node394
    · exact tally_5_3_node395
    · exact tally_5_3_node396
    · exact tally_5_3_node397
theorem tally_5_3_node414 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 2 2 3 ⟨2,1,0,0,0⟩ [2,1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node398
    · exact tally_5_3_node399
    · exact tally_5_3_node400
    · exact tally_5_3_node401
    · exact tally_5_3_node402
    · exact tally_5_3_node403
    · exact tally_5_3_node404
    · exact tally_5_3_node405
    · exact tally_5_3_node406
    · exact tally_5_3_node407
    · exact tally_5_3_node408
    · exact tally_5_3_node409
    · exact tally_5_3_node410
    · exact tally_5_3_node411
    · exact tally_5_3_node412
    · exact tally_5_3_node413
theorem tally_5_3_node430 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 1 2 2 ⟨2,0,0,0,0⟩ [1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node381
    · exact tally_5_3_node414
    · exact tally_5_3_node415
    · exact tally_5_3_node416
    · exact tally_5_3_node417
    · exact tally_5_3_node418
    · exact tally_5_3_node419
    · exact tally_5_3_node420
    · exact tally_5_3_node421
    · exact tally_5_3_node422
    · exact tally_5_3_node423
    · exact tally_5_3_node424
    · exact tally_5_3_node425
    · exact tally_5_3_node426
    · exact tally_5_3_node427
    · exact tally_5_3_node428
    · exact tally_5_3_node429
theorem tally_5_3_node447 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 4 ⟨1,3,0,0,0⟩ [2,2,2,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node431
    · exact tally_5_3_node432
    · exact tally_5_3_node433
    · exact tally_5_3_node434
    · exact tally_5_3_node435
    · exact tally_5_3_node436
    · exact tally_5_3_node437
    · exact tally_5_3_node438
    · exact tally_5_3_node439
    · exact tally_5_3_node440
    · exact tally_5_3_node441
    · exact tally_5_3_node442
    · exact tally_5_3_node443
    · exact tally_5_3_node444
    · exact tally_5_3_node445
    · exact tally_5_3_node446
theorem tally_5_3_node463 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 2 2 3 ⟨1,2,0,0,0⟩ [2,2,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node447
    · exact tally_5_3_node448
    · exact tally_5_3_node449
    · exact tally_5_3_node450
    · exact tally_5_3_node451
    · exact tally_5_3_node452
    · exact tally_5_3_node453
    · exact tally_5_3_node454
    · exact tally_5_3_node455
    · exact tally_5_3_node456
    · exact tally_5_3_node457
    · exact tally_5_3_node458
    · exact tally_5_3_node459
    · exact tally_5_3_node460
    · exact tally_5_3_node461
    · exact tally_5_3_node462
theorem tally_5_3_node479 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 2 2 2 ⟨1,1,0,0,0⟩ [2,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node463
    · exact tally_5_3_node464
    · exact tally_5_3_node465
    · exact tally_5_3_node466
    · exact tally_5_3_node467
    · exact tally_5_3_node468
    · exact tally_5_3_node469
    · exact tally_5_3_node470
    · exact tally_5_3_node471
    · exact tally_5_3_node472
    · exact tally_5_3_node473
    · exact tally_5_3_node474
    · exact tally_5_3_node475
    · exact tally_5_3_node476
    · exact tally_5_3_node477
    · exact tally_5_3_node478
theorem tally_5_3_node495 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 4 2 2 ⟨1,0,1,0,0⟩ [4,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node481
    · exact tally_5_3_node482
    · exact tally_5_3_node483
    · exact tally_5_3_node484
    · exact tally_5_3_node485
    · exact tally_5_3_node486
    · exact tally_5_3_node487
    · exact tally_5_3_node488
    · exact tally_5_3_node489
    · exact tally_5_3_node490
    · exact tally_5_3_node491
    · exact tally_5_3_node492
    · exact tally_5_3_node493
    · exact tally_5_3_node494
theorem tally_5_3_node509 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 7 1 2 1 ⟨1,0,0,0,0⟩ [1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node430
    · exact tally_5_3_node479
    · exact tally_5_3_node480
    · exact tally_5_3_node495
    · exact tally_5_3_node496
    · exact tally_5_3_node497
    · exact tally_5_3_node498
    · exact tally_5_3_node499
    · exact tally_5_3_node500
    · exact tally_5_3_node501
    · exact tally_5_3_node502
    · exact tally_5_3_node503
    · exact tally_5_3_node504
    · exact tally_5_3_node505
    · exact tally_5_3_node506
    · exact tally_5_3_node507
    · exact tally_5_3_node508
theorem tally_5_3_node526 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 2 2 4 ⟨0,4,0,0,0⟩ [2,2,2,2] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node510
    · exact tally_5_3_node511
    · exact tally_5_3_node512
    · exact tally_5_3_node513
    · exact tally_5_3_node514
    · exact tally_5_3_node515
    · exact tally_5_3_node516
    · exact tally_5_3_node517
    · exact tally_5_3_node518
    · exact tally_5_3_node519
    · exact tally_5_3_node520
    · exact tally_5_3_node521
    · exact tally_5_3_node522
    · exact tally_5_3_node523
    · exact tally_5_3_node524
    · exact tally_5_3_node525
theorem tally_5_3_node542 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 5 2 2 3 ⟨0,3,0,0,0⟩ [2,2,2] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node526
    · exact tally_5_3_node527
    · exact tally_5_3_node528
    · exact tally_5_3_node529
    · exact tally_5_3_node530
    · exact tally_5_3_node531
    · exact tally_5_3_node532
    · exact tally_5_3_node533
    · exact tally_5_3_node534
    · exact tally_5_3_node535
    · exact tally_5_3_node536
    · exact tally_5_3_node537
    · exact tally_5_3_node538
    · exact tally_5_3_node539
    · exact tally_5_3_node540
    · exact tally_5_3_node541
theorem tally_5_3_node558 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 2 2 2 ⟨0,2,0,0,0⟩ [2,2] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node542
    · exact tally_5_3_node543
    · exact tally_5_3_node544
    · exact tally_5_3_node545
    · exact tally_5_3_node546
    · exact tally_5_3_node547
    · exact tally_5_3_node548
    · exact tally_5_3_node549
    · exact tally_5_3_node550
    · exact tally_5_3_node551
    · exact tally_5_3_node552
    · exact tally_5_3_node553
    · exact tally_5_3_node554
    · exact tally_5_3_node555
    · exact tally_5_3_node556
    · exact tally_5_3_node557
theorem tally_5_3_node574 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 4 2 2 ⟨0,1,1,0,0⟩ [4,2] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node560
    · exact tally_5_3_node561
    · exact tally_5_3_node562
    · exact tally_5_3_node563
    · exact tally_5_3_node564
    · exact tally_5_3_node565
    · exact tally_5_3_node566
    · exact tally_5_3_node567
    · exact tally_5_3_node568
    · exact tally_5_3_node569
    · exact tally_5_3_node570
    · exact tally_5_3_node571
    · exact tally_5_3_node572
    · exact tally_5_3_node573
theorem tally_5_3_node588 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 7 2 2 1 ⟨0,1,0,0,0⟩ [2] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node558
    · exact tally_5_3_node559
    · exact tally_5_3_node574
    · exact tally_5_3_node575
    · exact tally_5_3_node576
    · exact tally_5_3_node577
    · exact tally_5_3_node578
    · exact tally_5_3_node579
    · exact tally_5_3_node580
    · exact tally_5_3_node581
    · exact tally_5_3_node582
    · exact tally_5_3_node583
    · exact tally_5_3_node584
    · exact tally_5_3_node585
    · exact tally_5_3_node586
    · exact tally_5_3_node587
theorem tally_5_3_node604 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 6 4 2 2 ⟨0,0,2,0,0⟩ [4,4] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node590
    · exact tally_5_3_node591
    · exact tally_5_3_node592
    · exact tally_5_3_node593
    · exact tally_5_3_node594
    · exact tally_5_3_node595
    · exact tally_5_3_node596
    · exact tally_5_3_node597
    · exact tally_5_3_node598
    · exact tally_5_3_node599
    · exact tally_5_3_node600
    · exact tally_5_3_node601
    · exact tally_5_3_node602
    · exact tally_5_3_node603
theorem tally_5_3_node618 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 7 4 2 1 ⟨0,0,1,0,0⟩ [4] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node604
    · exact tally_5_3_node605
    · exact tally_5_3_node606
    · exact tally_5_3_node607
    · exact tally_5_3_node608
    · exact tally_5_3_node609
    · exact tally_5_3_node610
    · exact tally_5_3_node611
    · exact tally_5_3_node612
    · exact tally_5_3_node613
    · exact tally_5_3_node614
    · exact tally_5_3_node615
    · exact tally_5_3_node616
    · exact tally_5_3_node617
theorem tally_5_3_node632 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩,⟨20,1,0,⟨0,0,1,0,1⟩⟩,⟨21,1,0,⟨1,0,1,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_3_node330
    · exact tally_5_3_node509
    · exact tally_5_3_node588
    · exact tally_5_3_node589
    · exact tally_5_3_node618
    · exact tally_5_3_node619
    · exact tally_5_3_node620
    · exact tally_5_3_node621
    · exact tally_5_3_node622
    · exact tally_5_3_node623
    · exact tally_5_3_node624
    · exact tally_5_3_node625
    · exact tally_5_3_node626
    · exact tally_5_3_node627
    · exact tally_5_3_node628
    · exact tally_5_3_node629
    · exact tally_5_3_node630
    · exact tally_5_3_node631
theorem tally_5_3_covered {rows : List Nat} (h : CandidateRows 5 8915072 rows) :
    ∃ p, packedCutCheck 5 8915072 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_3_menu_complete tally_5_3_node632 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_3_checked _ _ hp⟩
#print axioms tally_5_3_covered
end Erdos151.Order67.RankTwelveSupport
