import Order67ThirteenHighTwelveTally5Core6Part000
import Order67ThirteenHighTwelveTally5Core6Part001
import Order67ThirteenHighTwelveTally5Core6Part002

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_6_node18 : tallyRows 5 15221248 tally_5_6_found tally_5_6_menu 6 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_6_node0
    · exact tally_5_6_node1
    · exact tally_5_6_node2
    · exact tally_5_6_node3
    · exact tally_5_6_node4
    · exact tally_5_6_node5
    · exact tally_5_6_node6
    · exact tally_5_6_node7
    · exact tally_5_6_node8
    · exact tally_5_6_node9
    · exact tally_5_6_node10
    · exact tally_5_6_node11
    · exact tally_5_6_node12
    · exact tally_5_6_node13
    · exact tally_5_6_node14
    · exact tally_5_6_node15
    · exact tally_5_6_node16
    · exact tally_5_6_node17
theorem tally_5_6_node36 : tallyRows 5 15221248 tally_5_6_found tally_5_6_menu 6 1 2 1 ⟨1,0,0,0,0⟩ [1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_6_node19
    · exact tally_5_6_node20
    · exact tally_5_6_node21
    · exact tally_5_6_node22
    · exact tally_5_6_node23
    · exact tally_5_6_node24
    · exact tally_5_6_node25
    · exact tally_5_6_node26
    · exact tally_5_6_node27
    · exact tally_5_6_node28
    · exact tally_5_6_node29
    · exact tally_5_6_node30
    · exact tally_5_6_node31
    · exact tally_5_6_node32
    · exact tally_5_6_node33
    · exact tally_5_6_node34
    · exact tally_5_6_node35
theorem tally_5_6_node53 : tallyRows 5 15221248 tally_5_6_found tally_5_6_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_6_node18
    · exact tally_5_6_node36
    · exact tally_5_6_node37
    · exact tally_5_6_node38
    · exact tally_5_6_node39
    · exact tally_5_6_node40
    · exact tally_5_6_node41
    · exact tally_5_6_node42
    · exact tally_5_6_node43
    · exact tally_5_6_node44
    · exact tally_5_6_node45
    · exact tally_5_6_node46
    · exact tally_5_6_node47
    · exact tally_5_6_node48
    · exact tally_5_6_node49
    · exact tally_5_6_node50
    · exact tally_5_6_node51
    · exact tally_5_6_node52
theorem tally_5_6_node71 : tallyRows 5 15221248 tally_5_6_found tally_5_6_menu 6 1 2 2 ⟨2,0,0,0,0⟩ [1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_6_node54
    · exact tally_5_6_node55
    · exact tally_5_6_node56
    · exact tally_5_6_node57
    · exact tally_5_6_node58
    · exact tally_5_6_node59
    · exact tally_5_6_node60
    · exact tally_5_6_node61
    · exact tally_5_6_node62
    · exact tally_5_6_node63
    · exact tally_5_6_node64
    · exact tally_5_6_node65
    · exact tally_5_6_node66
    · exact tally_5_6_node67
    · exact tally_5_6_node68
    · exact tally_5_6_node69
    · exact tally_5_6_node70
theorem tally_5_6_node88 : tallyRows 5 15221248 tally_5_6_found tally_5_6_menu 7 1 2 1 ⟨1,0,0,0,0⟩ [1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_6_node71
    · exact tally_5_6_node72
    · exact tally_5_6_node73
    · exact tally_5_6_node74
    · exact tally_5_6_node75
    · exact tally_5_6_node76
    · exact tally_5_6_node77
    · exact tally_5_6_node78
    · exact tally_5_6_node79
    · exact tally_5_6_node80
    · exact tally_5_6_node81
    · exact tally_5_6_node82
    · exact tally_5_6_node83
    · exact tally_5_6_node84
    · exact tally_5_6_node85
    · exact tally_5_6_node86
    · exact tally_5_6_node87
theorem tally_5_6_node105 : tallyRows 5 15221248 tally_5_6_found tally_5_6_menu 7 2 2 1 ⟨0,1,0,0,0⟩ [2] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_6_node89
    · exact tally_5_6_node90
    · exact tally_5_6_node91
    · exact tally_5_6_node92
    · exact tally_5_6_node93
    · exact tally_5_6_node94
    · exact tally_5_6_node95
    · exact tally_5_6_node96
    · exact tally_5_6_node97
    · exact tally_5_6_node98
    · exact tally_5_6_node99
    · exact tally_5_6_node100
    · exact tally_5_6_node101
    · exact tally_5_6_node102
    · exact tally_5_6_node103
    · exact tally_5_6_node104
theorem tally_5_6_node121 : tallyRows 5 15221248 tally_5_6_found tally_5_6_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_6_node53
    · exact tally_5_6_node88
    · exact tally_5_6_node105
    · exact tally_5_6_node106
    · exact tally_5_6_node107
    · exact tally_5_6_node108
    · exact tally_5_6_node109
    · exact tally_5_6_node110
    · exact tally_5_6_node111
    · exact tally_5_6_node112
    · exact tally_5_6_node113
    · exact tally_5_6_node114
    · exact tally_5_6_node115
    · exact tally_5_6_node116
    · exact tally_5_6_node117
    · exact tally_5_6_node118
    · exact tally_5_6_node119
    · exact tally_5_6_node120
theorem tally_5_6_covered {rows : List Nat} (h : CandidateRows 5 15221248 rows) :
    ∃ p, packedCutCheck 5 15221248 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_6_menu_complete tally_5_6_node121 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_6_checked _ _ hp⟩
#print axioms tally_5_6_covered
end Erdos151.Order67.RankTwelveSupport
