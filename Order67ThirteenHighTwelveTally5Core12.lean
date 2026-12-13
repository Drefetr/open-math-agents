import Order67ThirteenHighTwelveTally5Core12Part000
import Order67ThirteenHighTwelveTally5Core12Part001
import Order67ThirteenHighTwelveTally5Core12Part002

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_12_node17 : tallyRows 5 16269840 tally_5_12_found tally_5_12_menu 6 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_12_node0
    · exact tally_5_12_node1
    · exact tally_5_12_node2
    · exact tally_5_12_node3
    · exact tally_5_12_node4
    · exact tally_5_12_node5
    · exact tally_5_12_node6
    · exact tally_5_12_node7
    · exact tally_5_12_node8
    · exact tally_5_12_node9
    · exact tally_5_12_node10
    · exact tally_5_12_node11
    · exact tally_5_12_node12
    · exact tally_5_12_node13
    · exact tally_5_12_node14
    · exact tally_5_12_node15
    · exact tally_5_12_node16
theorem tally_5_12_node34 : tallyRows 5 16269840 tally_5_12_found tally_5_12_menu 6 1 2 1 ⟨1,0,0,0,0⟩ [1,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_12_node18
    · exact tally_5_12_node19
    · exact tally_5_12_node20
    · exact tally_5_12_node21
    · exact tally_5_12_node22
    · exact tally_5_12_node23
    · exact tally_5_12_node24
    · exact tally_5_12_node25
    · exact tally_5_12_node26
    · exact tally_5_12_node27
    · exact tally_5_12_node28
    · exact tally_5_12_node29
    · exact tally_5_12_node30
    · exact tally_5_12_node31
    · exact tally_5_12_node32
    · exact tally_5_12_node33
theorem tally_5_12_node50 : tallyRows 5 16269840 tally_5_12_found tally_5_12_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_12_node17
    · exact tally_5_12_node34
    · exact tally_5_12_node35
    · exact tally_5_12_node36
    · exact tally_5_12_node37
    · exact tally_5_12_node38
    · exact tally_5_12_node39
    · exact tally_5_12_node40
    · exact tally_5_12_node41
    · exact tally_5_12_node42
    · exact tally_5_12_node43
    · exact tally_5_12_node44
    · exact tally_5_12_node45
    · exact tally_5_12_node46
    · exact tally_5_12_node47
    · exact tally_5_12_node48
    · exact tally_5_12_node49
theorem tally_5_12_node67 : tallyRows 5 16269840 tally_5_12_found tally_5_12_menu 6 1 2 2 ⟨2,0,0,0,0⟩ [1,1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_12_node51
    · exact tally_5_12_node52
    · exact tally_5_12_node53
    · exact tally_5_12_node54
    · exact tally_5_12_node55
    · exact tally_5_12_node56
    · exact tally_5_12_node57
    · exact tally_5_12_node58
    · exact tally_5_12_node59
    · exact tally_5_12_node60
    · exact tally_5_12_node61
    · exact tally_5_12_node62
    · exact tally_5_12_node63
    · exact tally_5_12_node64
    · exact tally_5_12_node65
    · exact tally_5_12_node66
theorem tally_5_12_node83 : tallyRows 5 16269840 tally_5_12_found tally_5_12_menu 7 1 2 1 ⟨1,0,0,0,0⟩ [1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_12_node67
    · exact tally_5_12_node68
    · exact tally_5_12_node69
    · exact tally_5_12_node70
    · exact tally_5_12_node71
    · exact tally_5_12_node72
    · exact tally_5_12_node73
    · exact tally_5_12_node74
    · exact tally_5_12_node75
    · exact tally_5_12_node76
    · exact tally_5_12_node77
    · exact tally_5_12_node78
    · exact tally_5_12_node79
    · exact tally_5_12_node80
    · exact tally_5_12_node81
    · exact tally_5_12_node82
theorem tally_5_12_node99 : tallyRows 5 16269840 tally_5_12_found tally_5_12_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_12_node50
    · exact tally_5_12_node83
    · exact tally_5_12_node84
    · exact tally_5_12_node85
    · exact tally_5_12_node86
    · exact tally_5_12_node87
    · exact tally_5_12_node88
    · exact tally_5_12_node89
    · exact tally_5_12_node90
    · exact tally_5_12_node91
    · exact tally_5_12_node92
    · exact tally_5_12_node93
    · exact tally_5_12_node94
    · exact tally_5_12_node95
    · exact tally_5_12_node96
    · exact tally_5_12_node97
    · exact tally_5_12_node98
theorem tally_5_12_covered {rows : List Nat} (h : CandidateRows 5 16269840 rows) :
    ∃ p, packedCutCheck 5 16269840 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_12_menu_complete tally_5_12_node99 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_12_checked _ _ hp⟩
#print axioms tally_5_12_covered
end Erdos151.Order67.RankTwelveSupport
