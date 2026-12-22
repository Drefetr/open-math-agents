import Order67ThirteenHighTwelveTallPairMenu

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 90000

def tall_2_0_b0 : List (Nat × Nat) := [(3486657741358080, 50), (3486657774911488, 50), (3486657774912512, 50), (3486657774945280, 49)]
theorem tall_2_0_b0_ok : tall_2_0_b0.all (fun z => wideFloorReplay 2 2 0 z.1 z.2) = true := by decide +kernel
def tall_2_0_b1 : List (Nat × Nat) := [(3486657775927296, 50), (3486657775960064, 50), (3486657775961088, 50), (3486657775992832, 49)]
theorem tall_2_0_b1_ok : tall_2_0_b1.all (fun z => wideFloorReplay 2 2 0 z.1 z.2) = true := by decide +kernel
def tall_2_0_b2 : List (Nat × Nat) := [(3486657775993856, 791), (3486657775994880, 49), (3486657776025600, 790), (3486657776026624, 3250294)]
theorem tall_2_0_b2_ok : tall_2_0_b2.all (fun z => wideFloorReplay 2 2 0 z.1 z.2) = true := by decide +kernel
def tall_2_0_b3 : List (Nat × Nat) := [(3486657776027648, 790), (3486657776028672, 3245925)]
theorem tall_2_0_b3_ok : tall_2_0_b3.all (fun z => wideFloorReplay 2 2 0 z.1 z.2) = true := by decide +kernel

theorem tall_2_0_covered {rs : List Nat} (hr : WideMarkedRows 2 2 0 rs) (ht : wideTall 2 0 (packMasks rs) = true) :
  ∃ tr, positiveFloorTraceRejected (packedCutRows 2 0 (packMasks rs)) ((2^2-1) <<< 2) tr = true := by
  apply tall_floor_group_covered [tall_2_0_b0, tall_2_0_b1, tall_2_0_b2, tall_2_0_b3] _ _ hr ht
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact tall_2_0_b0_ok
    · exact tall_2_0_b1_ok
    · exact tall_2_0_b2_ok
    · exact tall_2_0_b3_ok

#print axioms tall_2_0_covered
end Erdos151.Order67.RankTwelveSupport
