import Order67ThirteenHighTwelveTally5Core7Part000
import Order67ThirteenHighTwelveTally5Core7Part001
import Order67ThirteenHighTwelveTally5Core7Part002

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_7_node15 : tallyRows 5 13123618 tally_5_7_found tally_5_7_menu 6 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_7_node0
    · exact tally_5_7_node1
    · exact tally_5_7_node2
    · exact tally_5_7_node3
    · exact tally_5_7_node4
    · exact tally_5_7_node5
    · exact tally_5_7_node6
    · exact tally_5_7_node7
    · exact tally_5_7_node8
    · exact tally_5_7_node9
    · exact tally_5_7_node10
    · exact tally_5_7_node11
    · exact tally_5_7_node12
    · exact tally_5_7_node13
    · exact tally_5_7_node14
theorem tally_5_7_node30 : tallyRows 5 13123618 tally_5_7_found tally_5_7_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_7_node15
    · exact tally_5_7_node16
    · exact tally_5_7_node17
    · exact tally_5_7_node18
    · exact tally_5_7_node19
    · exact tally_5_7_node20
    · exact tally_5_7_node21
    · exact tally_5_7_node22
    · exact tally_5_7_node23
    · exact tally_5_7_node24
    · exact tally_5_7_node25
    · exact tally_5_7_node26
    · exact tally_5_7_node27
    · exact tally_5_7_node28
    · exact tally_5_7_node29
theorem tally_5_7_node45 : tallyRows 5 13123618 tally_5_7_found tally_5_7_menu 7 1 2 1 ⟨1,0,0,0,0⟩ [1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_7_node31
    · exact tally_5_7_node32
    · exact tally_5_7_node33
    · exact tally_5_7_node34
    · exact tally_5_7_node35
    · exact tally_5_7_node36
    · exact tally_5_7_node37
    · exact tally_5_7_node38
    · exact tally_5_7_node39
    · exact tally_5_7_node40
    · exact tally_5_7_node41
    · exact tally_5_7_node42
    · exact tally_5_7_node43
    · exact tally_5_7_node44
theorem tally_5_7_node59 : tallyRows 5 13123618 tally_5_7_found tally_5_7_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_7_node30
    · exact tally_5_7_node45
    · exact tally_5_7_node46
    · exact tally_5_7_node47
    · exact tally_5_7_node48
    · exact tally_5_7_node49
    · exact tally_5_7_node50
    · exact tally_5_7_node51
    · exact tally_5_7_node52
    · exact tally_5_7_node53
    · exact tally_5_7_node54
    · exact tally_5_7_node55
    · exact tally_5_7_node56
    · exact tally_5_7_node57
    · exact tally_5_7_node58
theorem tally_5_7_covered {rows : List Nat} (h : CandidateRows 5 13123618 rows) :
    ∃ p, packedCutCheck 5 13123618 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_7_menu_complete tally_5_7_node59 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_7_checked _ _ hp⟩
#print axioms tally_5_7_covered
end Erdos151.Order67.RankTwelveSupport
