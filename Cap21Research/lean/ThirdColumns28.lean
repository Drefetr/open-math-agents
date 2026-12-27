import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle28 : plan28.idleLine := by decide +kernel
theorem lines28 : caps28.side := by decide +kernel
theorem vectors28 : plan28.vectors := by decide +kernel
theorem table28 : fast28.checked := by decide +kernel

theorem tag_28_8 : caps28.tagTest 8 := by decide +kernel
theorem tag_28_9 : caps28.tagTest 9 := by decide +kernel
theorem tag_28_10 : caps28.tagTest 10 := by decide +kernel
theorem tag_28_11 : caps28.tagTest 11 := by decide +kernel
theorem tag_28_12 : caps28.tagTest 12 := by decide +kernel
theorem tag_28_13 : caps28.tagTest 13 := by decide +kernel
theorem tag_28_14 : caps28.tagTest 14 := by decide +kernel
theorem tag_28_15 : caps28.tagTest 15 := by decide +kernel
theorem tag_28_16 : caps28.tagTest 16 := by decide +kernel
theorem tag_28_17 : caps28.tagTest 17 := by decide +kernel
theorem tag_28_18 : caps28.tagTest 18 := by decide +kernel
theorem tag_28_19 : caps28.tagTest 19 := by decide +kernel
theorem tag_28_20 : caps28.tagTest 20 := by decide +kernel
theorem tag_28_21 : caps28.tagTest 21 := by decide +kernel
theorem stay_28_8 : fast28.test 8 := by decide +kernel
theorem stay_28_9 : fast28.test 9 := by decide +kernel
theorem stay_28_10 : fast28.test 10 := by decide +kernel
theorem stay_28_11 : fast28.test 11 := by decide +kernel
theorem stay_28_12 : fast28.test 12 := by decide +kernel
theorem stay_28_13 : fast28.test 13 := by decide +kernel
theorem stay_28_14 : fast28.test 14 := by decide +kernel
theorem stay_28_15 : fast28.test 15 := by decide +kernel
theorem stay_28_16 : fast28.test 16 := by decide +kernel
theorem stay_28_17 : fast28.test 17 := by decide +kernel
theorem stay_28_18 : fast28.test 18 := by decide +kernel
theorem stay_28_19 : fast28.test 19 := by decide +kernel
theorem stay_28_20 : fast28.test 20 := by decide +kernel
theorem stay_28_21 : fast28.test 21 := by decide +kernel

theorem checked28 : Certified caps28 := by
  refine ⟨lines28,idle28,vectors28,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps28.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_28_8,tag_28_9,tag_28_10,tag_28_11,tag_28_12,tag_28_13,tag_28_14,
      tag_28_15,tag_28_16,tag_28_17,tag_28_18,tag_28_19,tag_28_20,tag_28_21,by simp⟩
  · apply checkStay table28
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast28.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_28_8,stay_28_9,stay_28_10,stay_28_11,stay_28_12,stay_28_13,stay_28_14,
      stay_28_15,stay_28_16,stay_28_17,stay_28_18,stay_28_19,stay_28_20,stay_28_21,by simp⟩

#print axioms checked28
end Erdos151.Cap21.Limit.StepThree
