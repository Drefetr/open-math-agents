import Order67ThirteenHighTwelveTally3Core0Part000
import Order67ThirteenHighTwelveTally3Core0Part001
import Order67ThirteenHighTwelveTally3Core0Part002

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_3_0_node8 : tallyRows 3 0 tally_3_0_found tally_3_0_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0,0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_3_0_node0
    · exact tally_3_0_node1
    · exact tally_3_0_node2
    · exact tally_3_0_node3
    · exact tally_3_0_node4
    · exact tally_3_0_node5
    · exact tally_3_0_node6
    · exact tally_3_0_node7
theorem tally_3_0_node16 : tallyRows 3 0 tally_3_0_found tally_3_0_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_3_0_node8
    · exact tally_3_0_node9
    · exact tally_3_0_node10
    · exact tally_3_0_node11
    · exact tally_3_0_node12
    · exact tally_3_0_node13
    · exact tally_3_0_node14
    · exact tally_3_0_node15
theorem tally_3_0_node24 : tallyRows 3 0 tally_3_0_found tally_3_0_menu 9 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_3_0_node16
    · exact tally_3_0_node17
    · exact tally_3_0_node18
    · exact tally_3_0_node19
    · exact tally_3_0_node20
    · exact tally_3_0_node21
    · exact tally_3_0_node22
    · exact tally_3_0_node23
theorem tally_3_0_node32 : tallyRows 3 0 tally_3_0_found tally_3_0_menu 10 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_3_0_node24
    · exact tally_3_0_node25
    · exact tally_3_0_node26
    · exact tally_3_0_node27
    · exact tally_3_0_node28
    · exact tally_3_0_node29
    · exact tally_3_0_node30
    · exact tally_3_0_node31
theorem tally_3_0_covered {rows : List Nat} (h : CandidateRows 3 0 rows) :
    ∃ p, packedCutCheck 3 0 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 3 ≤ 5) tally_3_0_menu_complete tally_3_0_node32 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_3_0_checked _ _ hp⟩
#print axioms tally_3_0_covered
end Erdos151.Order67.RankTwelveSupport
