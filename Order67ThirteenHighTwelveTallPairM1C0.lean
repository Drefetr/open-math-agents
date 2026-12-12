import Order67ThirteenHighTwelveTallPairMenu

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 90000

def tall_1_0_b0 : List (Nat × Nat) := [(3486656667616288, 50), (3486657741358080, 50), (3486657741358112, 50), (3486657741390880, 50)]
theorem tall_1_0_b0_ok : tall_1_0_b0.all (fun z => wideFloorReplay 1 2 0 z.1 z.2) = true := by decide +kernel
def tall_1_0_b1 : List (Nat × Nat) := [(3486657774911488, 50), (3486657774912512, 50), (3486657774912544, 50), (3486657774945280, 50)]
theorem tall_1_0_b1_ok : tall_1_0_b1.all (fun z => wideFloorReplay 1 2 0 z.1 z.2) = true := by decide +kernel
def tall_1_0_b2 : List (Nat × Nat) := [(3486657774945312, 50), (3486657774946336, 49), (3486657775927296, 50), (3486657775960064, 50)]
theorem tall_1_0_b2_ok : tall_1_0_b2.all (fun z => wideFloorReplay 1 2 0 z.1 z.2) = true := by decide +kernel
def tall_1_0_b3 : List (Nat × Nat) := [(3486657775961088, 50), (3486657775961120, 50), (3486657775992832, 50), (3486657775993856, 50)]
theorem tall_1_0_b3_ok : tall_1_0_b3.all (fun z => wideFloorReplay 1 2 0 z.1 z.2) = true := by decide +kernel
def tall_1_0_b4 : List (Nat × Nat) := [(3486657775993888, 50), (3486657775994880, 49), (3486657775994912, 49), (3486657775994944, 49)]
theorem tall_1_0_b4_ok : tall_1_0_b4.all (fun z => wideFloorReplay 1 2 0 z.1 z.2) = true := by decide +kernel
def tall_1_0_b5 : List (Nat × Nat) := [(3486657776025600, 50), (3486657776026624, 50), (3486657776026656, 50), (3486657776027648, 49)]
theorem tall_1_0_b5_ok : tall_1_0_b5.all (fun z => wideFloorReplay 1 2 0 z.1 z.2) = true := by decide +kernel
def tall_1_0_b6 : List (Nat × Nat) := [(3486657776027680, 202870), (3486657776027712, 49), (3486657776028672, 202597), (3486657776028704, 52004709)]
theorem tall_1_0_b6_ok : tall_1_0_b6.all (fun z => wideFloorReplay 1 2 0 z.1 z.2) = true := by decide +kernel
def tall_1_0_b7 : List (Nat × Nat) := [(3486657776028736, 202597), (3486657776028768, 51934804)]
theorem tall_1_0_b7_ok : tall_1_0_b7.all (fun z => wideFloorReplay 1 2 0 z.1 z.2) = true := by decide +kernel

theorem tall_1_0_covered {rs : List Nat} (hr : WideMarkedRows 1 2 0 rs) (ht : wideTall 2 0 (packMasks rs) = true) :
  ∃ tr, positiveFloorTraceRejected (packedCutRows 2 0 (packMasks rs)) ((2^1-1) <<< 2) tr = true := by
  apply tall_floor_group_covered [tall_1_0_b0, tall_1_0_b1, tall_1_0_b2, tall_1_0_b3, tall_1_0_b4, tall_1_0_b5, tall_1_0_b6, tall_1_0_b7] _ _ hr ht
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tall_1_0_b0_ok
    · exact tall_1_0_b1_ok
    · exact tall_1_0_b2_ok
    · exact tall_1_0_b3_ok
    · exact tall_1_0_b4_ok
    · exact tall_1_0_b5_ok
    · exact tall_1_0_b6_ok
    · exact tall_1_0_b7_ok

#print axioms tall_1_0_covered
end Erdos151.Order67.RankTwelveSupport
