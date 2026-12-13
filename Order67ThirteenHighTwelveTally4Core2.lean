import Order67ThirteenHighTwelveTally4Core2Part000

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_4_2_node10 : tallyRows 4 205056 tally_4_2_found tally_4_2_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_2_node0
    · exact tally_4_2_node1
    · exact tally_4_2_node2
    · exact tally_4_2_node3
    · exact tally_4_2_node4
    · exact tally_4_2_node5
    · exact tally_4_2_node6
    · exact tally_4_2_node7
    · exact tally_4_2_node8
    · exact tally_4_2_node9
theorem tally_4_2_node20 : tallyRows 4 205056 tally_4_2_found tally_4_2_menu 9 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_2_node10
    · exact tally_4_2_node11
    · exact tally_4_2_node12
    · exact tally_4_2_node13
    · exact tally_4_2_node14
    · exact tally_4_2_node15
    · exact tally_4_2_node16
    · exact tally_4_2_node17
    · exact tally_4_2_node18
    · exact tally_4_2_node19
theorem tally_4_2_covered {rows : List Nat} (h : CandidateRows 4 205056 rows) :
    ∃ p, packedCutCheck 4 205056 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 4 ≤ 5) tally_4_2_menu_complete tally_4_2_node20 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_4_2_checked _ _ hp⟩
#print axioms tally_4_2_covered
end Erdos151.Order67.RankTwelveSupport
