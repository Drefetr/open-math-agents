import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle61 : plan61.idleLine := by decide +kernel
theorem lines61 : caps61.side := by decide +kernel
theorem vectors61 : plan61.vectors := by decide +kernel
theorem table61 : fast61.checked := by decide +kernel

theorem tag_61_8 : caps61.tagTest 8 := by decide +kernel
theorem tag_61_9 : caps61.tagTest 9 := by decide +kernel
theorem tag_61_10 : caps61.tagTest 10 := by decide +kernel
theorem tag_61_11 : caps61.tagTest 11 := by decide +kernel
theorem tag_61_12 : caps61.tagTest 12 := by decide +kernel
theorem tag_61_13 : caps61.tagTest 13 := by decide +kernel
theorem tag_61_14 : caps61.tagTest 14 := by decide +kernel
theorem tag_61_15 : caps61.tagTest 15 := by decide +kernel
theorem tag_61_16 : caps61.tagTest 16 := by decide +kernel
theorem tag_61_17 : caps61.tagTest 17 := by decide +kernel
theorem tag_61_18 : caps61.tagTest 18 := by decide +kernel
theorem tag_61_19 : caps61.tagTest 19 := by decide +kernel
theorem tag_61_20 : caps61.tagTest 20 := by decide +kernel
theorem tag_61_21 : caps61.tagTest 21 := by decide +kernel
theorem stay_61_8 : fast61.test 8 := by decide +kernel
theorem stay_61_9 : fast61.test 9 := by decide +kernel
theorem stay_61_10 : fast61.test 10 := by decide +kernel
theorem stay_61_11 : fast61.test 11 := by decide +kernel
theorem stay_61_12 : fast61.test 12 := by decide +kernel
theorem stay_61_13 : fast61.test 13 := by decide +kernel
theorem stay_61_14 : fast61.test 14 := by decide +kernel
theorem stay_61_15 : fast61.test 15 := by decide +kernel
theorem stay_61_16 : fast61.test 16 := by decide +kernel
theorem stay_61_17 : fast61.test 17 := by decide +kernel
theorem stay_61_18 : fast61.test 18 := by decide +kernel
theorem stay_61_19 : fast61.test 19 := by decide +kernel
theorem stay_61_20 : fast61.test 20 := by decide +kernel
theorem stay_61_21 : fast61.test 21 := by decide +kernel

theorem checked61 : Certified caps61 := by
  refine ⟨lines61,idle61,vectors61,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps61.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_61_8,tag_61_9,tag_61_10,tag_61_11,tag_61_12,tag_61_13,tag_61_14,
      tag_61_15,tag_61_16,tag_61_17,tag_61_18,tag_61_19,tag_61_20,tag_61_21,by simp⟩
  · apply checkStay table61
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast61.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_61_8,stay_61_9,stay_61_10,stay_61_11,stay_61_12,stay_61_13,stay_61_14,
      stay_61_15,stay_61_16,stay_61_17,stay_61_18,stay_61_19,stay_61_20,stay_61_21,by simp⟩

#print axioms checked61
end Erdos151.Cap21.Limit.StepThree
