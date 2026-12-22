import Order67ThirteenHighTwelveTally5Core9Part000
import Order67ThirteenHighTwelveTally5Core9Part001

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_9_node11 : tallyRows 5 13190438 tally_5_9_found tally_5_9_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_9_node0
    · exact tally_5_9_node1
    · exact tally_5_9_node2
    · exact tally_5_9_node3
    · exact tally_5_9_node4
    · exact tally_5_9_node5
    · exact tally_5_9_node6
    · exact tally_5_9_node7
    · exact tally_5_9_node8
    · exact tally_5_9_node9
    · exact tally_5_9_node10
theorem tally_5_9_node22 : tallyRows 5 13190438 tally_5_9_found tally_5_9_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_9_node11
    · exact tally_5_9_node12
    · exact tally_5_9_node13
    · exact tally_5_9_node14
    · exact tally_5_9_node15
    · exact tally_5_9_node16
    · exact tally_5_9_node17
    · exact tally_5_9_node18
    · exact tally_5_9_node19
    · exact tally_5_9_node20
    · exact tally_5_9_node21
theorem tally_5_9_covered {rows : List Nat} (h : CandidateRows 5 13190438 rows) :
    ∃ p, packedCutCheck 5 13190438 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_9_menu_complete tally_5_9_node22 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  simp at hp
#print axioms tally_5_9_covered
end Erdos151.Order67.RankTwelveSupport
