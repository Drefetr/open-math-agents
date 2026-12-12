import Order67ThirteenHighTwelveTally5Core8Part000
import Order67ThirteenHighTwelveTally5Core8Part001

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_8_node13 : tallyRows 5 13190404 tally_5_8_found tally_5_8_menu 6 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_8_node0
    · exact tally_5_8_node1
    · exact tally_5_8_node2
    · exact tally_5_8_node3
    · exact tally_5_8_node4
    · exact tally_5_8_node5
    · exact tally_5_8_node6
    · exact tally_5_8_node7
    · exact tally_5_8_node8
    · exact tally_5_8_node9
    · exact tally_5_8_node10
    · exact tally_5_8_node11
    · exact tally_5_8_node12
theorem tally_5_8_node26 : tallyRows 5 13190404 tally_5_8_found tally_5_8_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_8_node13
    · exact tally_5_8_node14
    · exact tally_5_8_node15
    · exact tally_5_8_node16
    · exact tally_5_8_node17
    · exact tally_5_8_node18
    · exact tally_5_8_node19
    · exact tally_5_8_node20
    · exact tally_5_8_node21
    · exact tally_5_8_node22
    · exact tally_5_8_node23
    · exact tally_5_8_node24
    · exact tally_5_8_node25
theorem tally_5_8_node39 : tallyRows 5 13190404 tally_5_8_found tally_5_8_menu 7 1 2 1 ⟨1,0,0,0,0⟩ [1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_8_node27
    · exact tally_5_8_node28
    · exact tally_5_8_node29
    · exact tally_5_8_node30
    · exact tally_5_8_node31
    · exact tally_5_8_node32
    · exact tally_5_8_node33
    · exact tally_5_8_node34
    · exact tally_5_8_node35
    · exact tally_5_8_node36
    · exact tally_5_8_node37
    · exact tally_5_8_node38
theorem tally_5_8_node51 : tallyRows 5 13190404 tally_5_8_found tally_5_8_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩,⟨19,1,0,⟨1,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_8_node26
    · exact tally_5_8_node39
    · exact tally_5_8_node40
    · exact tally_5_8_node41
    · exact tally_5_8_node42
    · exact tally_5_8_node43
    · exact tally_5_8_node44
    · exact tally_5_8_node45
    · exact tally_5_8_node46
    · exact tally_5_8_node47
    · exact tally_5_8_node48
    · exact tally_5_8_node49
    · exact tally_5_8_node50
theorem tally_5_8_covered {rows : List Nat} (h : CandidateRows 5 13190404 rows) :
    ∃ p, packedCutCheck 5 13190404 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_8_menu_complete tally_5_8_node51 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_8_checked _ _ hp⟩
#print axioms tally_5_8_covered
end Erdos151.Order67.RankTwelveSupport
