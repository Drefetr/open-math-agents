import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle41 : plan41.idleLine := by decide +kernel
theorem lines41 : caps41.side := by decide +kernel
theorem vectors41 : plan41.vectors := by decide +kernel
theorem table41 : fast41.checked := by decide +kernel

theorem tag_41_8 : caps41.tagTest 8 := by decide +kernel
theorem tag_41_9 : caps41.tagTest 9 := by decide +kernel
theorem tag_41_10 : caps41.tagTest 10 := by decide +kernel
theorem tag_41_11 : caps41.tagTest 11 := by decide +kernel
theorem tag_41_12 : caps41.tagTest 12 := by decide +kernel
theorem tag_41_13 : caps41.tagTest 13 := by decide +kernel
theorem tag_41_14 : caps41.tagTest 14 := by decide +kernel
theorem tag_41_15 : caps41.tagTest 15 := by decide +kernel
theorem tag_41_16 : caps41.tagTest 16 := by decide +kernel
theorem tag_41_17 : caps41.tagTest 17 := by decide +kernel
theorem tag_41_18 : caps41.tagTest 18 := by decide +kernel
theorem tag_41_19 : caps41.tagTest 19 := by decide +kernel
theorem tag_41_20 : caps41.tagTest 20 := by decide +kernel
theorem tag_41_21 : caps41.tagTest 21 := by decide +kernel
theorem stay_41_8 : fast41.test 8 := by decide +kernel
theorem stay_41_9 : fast41.test 9 := by decide +kernel
theorem stay_41_10 : fast41.test 10 := by decide +kernel
theorem stay_41_11 : fast41.test 11 := by decide +kernel
theorem stay_41_12 : fast41.test 12 := by decide +kernel
theorem stay_41_13 : fast41.test 13 := by decide +kernel
theorem stay_41_14 : fast41.test 14 := by decide +kernel
theorem stay_41_15 : fast41.test 15 := by decide +kernel
theorem stay_41_16 : fast41.test 16 := by decide +kernel
theorem stay_41_17 : fast41.test 17 := by decide +kernel
theorem stay_41_18 : fast41.test 18 := by decide +kernel
theorem stay_41_19 : fast41.test 19 := by decide +kernel
theorem stay_41_20 : fast41.test 20 := by decide +kernel
theorem stay_41_21 : fast41.test 21 := by decide +kernel

theorem checked41 : Certified caps41 := by
  refine ⟨lines41,idle41,vectors41,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps41.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_41_8,tag_41_9,tag_41_10,tag_41_11,tag_41_12,tag_41_13,tag_41_14,
      tag_41_15,tag_41_16,tag_41_17,tag_41_18,tag_41_19,tag_41_20,tag_41_21,by simp⟩
  · apply checkStay table41
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast41.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_41_8,stay_41_9,stay_41_10,stay_41_11,stay_41_12,stay_41_13,stay_41_14,
      stay_41_15,stay_41_16,stay_41_17,stay_41_18,stay_41_19,stay_41_20,stay_41_21,by simp⟩

#print axioms checked41
end Erdos151.Cap21.Limit.StepThree
