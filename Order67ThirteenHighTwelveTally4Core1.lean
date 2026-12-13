import Order67ThirteenHighTwelveTally4Core1Part000

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_4_1_node12 : tallyRows 4 139264 tally_4_1_found tally_4_1_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_1_node0
    · exact tally_4_1_node1
    · exact tally_4_1_node2
    · exact tally_4_1_node3
    · exact tally_4_1_node4
    · exact tally_4_1_node5
    · exact tally_4_1_node6
    · exact tally_4_1_node7
    · exact tally_4_1_node8
    · exact tally_4_1_node9
    · exact tally_4_1_node10
    · exact tally_4_1_node11
theorem tally_4_1_node24 : tallyRows 4 139264 tally_4_1_found tally_4_1_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_1_node12
    · exact tally_4_1_node13
    · exact tally_4_1_node14
    · exact tally_4_1_node15
    · exact tally_4_1_node16
    · exact tally_4_1_node17
    · exact tally_4_1_node18
    · exact tally_4_1_node19
    · exact tally_4_1_node20
    · exact tally_4_1_node21
    · exact tally_4_1_node22
    · exact tally_4_1_node23
theorem tally_4_1_node36 : tallyRows 4 139264 tally_4_1_found tally_4_1_menu 9 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨11,1,0,⟨1,1,0,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_1_node24
    · exact tally_4_1_node25
    · exact tally_4_1_node26
    · exact tally_4_1_node27
    · exact tally_4_1_node28
    · exact tally_4_1_node29
    · exact tally_4_1_node30
    · exact tally_4_1_node31
    · exact tally_4_1_node32
    · exact tally_4_1_node33
    · exact tally_4_1_node34
    · exact tally_4_1_node35
theorem tally_4_1_covered {rows : List Nat} (h : CandidateRows 4 139264 rows) :
    ∃ p, packedCutCheck 4 139264 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 4 ≤ 5) tally_4_1_menu_complete tally_4_1_node36 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_4_1_checked _ _ hp⟩
#print axioms tally_4_1_covered
end Erdos151.Order67.RankTwelveSupport
