import Order67ThirteenHighTwelveTally4Core0Part000
import Order67ThirteenHighTwelveTally4Core0Part001

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_4_0_node16 : tallyRows 4 0 tally_4_0_found tally_4_0_menu 6 0 2 0 ⟨0,0,0,0,0⟩ [0,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_0_node0
    · exact tally_4_0_node1
    · exact tally_4_0_node2
    · exact tally_4_0_node3
    · exact tally_4_0_node4
    · exact tally_4_0_node5
    · exact tally_4_0_node6
    · exact tally_4_0_node7
    · exact tally_4_0_node8
    · exact tally_4_0_node9
    · exact tally_4_0_node10
    · exact tally_4_0_node11
    · exact tally_4_0_node12
    · exact tally_4_0_node13
    · exact tally_4_0_node14
    · exact tally_4_0_node15
theorem tally_4_0_node32 : tallyRows 4 0 tally_4_0_found tally_4_0_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_0_node16
    · exact tally_4_0_node17
    · exact tally_4_0_node18
    · exact tally_4_0_node19
    · exact tally_4_0_node20
    · exact tally_4_0_node21
    · exact tally_4_0_node22
    · exact tally_4_0_node23
    · exact tally_4_0_node24
    · exact tally_4_0_node25
    · exact tally_4_0_node26
    · exact tally_4_0_node27
    · exact tally_4_0_node28
    · exact tally_4_0_node29
    · exact tally_4_0_node30
    · exact tally_4_0_node31
theorem tally_4_0_node48 : tallyRows 4 0 tally_4_0_found tally_4_0_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_0_node32
    · exact tally_4_0_node33
    · exact tally_4_0_node34
    · exact tally_4_0_node35
    · exact tally_4_0_node36
    · exact tally_4_0_node37
    · exact tally_4_0_node38
    · exact tally_4_0_node39
    · exact tally_4_0_node40
    · exact tally_4_0_node41
    · exact tally_4_0_node42
    · exact tally_4_0_node43
    · exact tally_4_0_node44
    · exact tally_4_0_node45
    · exact tally_4_0_node46
    · exact tally_4_0_node47
theorem tally_4_0_node64 : tallyRows 4 0 tally_4_0_found tally_4_0_menu 8 1 2 1 ⟨1,0,0,0,0⟩ [1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_0_node49
    · exact tally_4_0_node50
    · exact tally_4_0_node51
    · exact tally_4_0_node52
    · exact tally_4_0_node53
    · exact tally_4_0_node54
    · exact tally_4_0_node55
    · exact tally_4_0_node56
    · exact tally_4_0_node57
    · exact tally_4_0_node58
    · exact tally_4_0_node59
    · exact tally_4_0_node60
    · exact tally_4_0_node61
    · exact tally_4_0_node62
    · exact tally_4_0_node63
theorem tally_4_0_node79 : tallyRows 4 0 tally_4_0_found tally_4_0_menu 9 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨15,2,0,⟨1,1,1,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_0_node48
    · exact tally_4_0_node64
    · exact tally_4_0_node65
    · exact tally_4_0_node66
    · exact tally_4_0_node67
    · exact tally_4_0_node68
    · exact tally_4_0_node69
    · exact tally_4_0_node70
    · exact tally_4_0_node71
    · exact tally_4_0_node72
    · exact tally_4_0_node73
    · exact tally_4_0_node74
    · exact tally_4_0_node75
    · exact tally_4_0_node76
    · exact tally_4_0_node77
    · exact tally_4_0_node78
theorem tally_4_0_covered {rows : List Nat} (h : CandidateRows 4 0 rows) :
    ∃ p, packedCutCheck 4 0 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 4 ≤ 5) tally_4_0_menu_complete tally_4_0_node79 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_4_0_checked _ _ hp⟩
#print axioms tally_4_0_covered
end Erdos151.Order67.RankTwelveSupport
