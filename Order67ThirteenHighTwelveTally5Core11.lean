import Order67ThirteenHighTwelveTally5Core11Part000
import Order67ThirteenHighTwelveTally5Core11Part001

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_11_node12 : tallyRows 5 14240144 tally_5_11_found tally_5_11_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_11_node0
    · exact tally_5_11_node1
    · exact tally_5_11_node2
    · exact tally_5_11_node3
    · exact tally_5_11_node4
    · exact tally_5_11_node5
    · exact tally_5_11_node6
    · exact tally_5_11_node7
    · exact tally_5_11_node8
    · exact tally_5_11_node9
    · exact tally_5_11_node10
    · exact tally_5_11_node11
theorem tally_5_11_node24 : tallyRows 5 14240144 tally_5_11_found tally_5_11_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨13,1,0,⟨1,0,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨18,1,0,⟨0,1,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_11_node12
    · exact tally_5_11_node13
    · exact tally_5_11_node14
    · exact tally_5_11_node15
    · exact tally_5_11_node16
    · exact tally_5_11_node17
    · exact tally_5_11_node18
    · exact tally_5_11_node19
    · exact tally_5_11_node20
    · exact tally_5_11_node21
    · exact tally_5_11_node22
    · exact tally_5_11_node23
theorem tally_5_11_covered {rows : List Nat} (h : CandidateRows 5 14240144 rows) :
    ∃ p, packedCutCheck 5 14240144 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_11_menu_complete tally_5_11_node24 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_11_checked _ _ hp⟩
#print axioms tally_5_11_covered
end Erdos151.Order67.RankTwelveSupport
