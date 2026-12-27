import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle62 : plan62.idleLine := by decide +kernel
theorem lines62 : caps62.side := by decide +kernel
theorem vectors62 : plan62.vectors := by decide +kernel
theorem table62 : fast62.checked := by decide +kernel

theorem tag_62_8 : caps62.tagTest 8 := by decide +kernel
theorem tag_62_9 : caps62.tagTest 9 := by decide +kernel
theorem tag_62_10 : caps62.tagTest 10 := by decide +kernel
theorem tag_62_11 : caps62.tagTest 11 := by decide +kernel
theorem tag_62_12 : caps62.tagTest 12 := by decide +kernel
theorem tag_62_13 : caps62.tagTest 13 := by decide +kernel
theorem tag_62_14 : caps62.tagTest 14 := by decide +kernel
theorem tag_62_15 : caps62.tagTest 15 := by decide +kernel
theorem tag_62_16 : caps62.tagTest 16 := by decide +kernel
theorem tag_62_17 : caps62.tagTest 17 := by decide +kernel
theorem tag_62_18 : caps62.tagTest 18 := by decide +kernel
theorem tag_62_19 : caps62.tagTest 19 := by decide +kernel
theorem tag_62_20 : caps62.tagTest 20 := by decide +kernel
theorem tag_62_21 : caps62.tagTest 21 := by decide +kernel
theorem stay_62_8 : fast62.test 8 := by decide +kernel
theorem stay_62_9 : fast62.test 9 := by decide +kernel
theorem stay_62_10 : fast62.test 10 := by decide +kernel
theorem stay_62_11 : fast62.test 11 := by decide +kernel
theorem stay_62_12 : fast62.test 12 := by decide +kernel
theorem stay_62_13 : fast62.test 13 := by decide +kernel
theorem stay_62_14 : fast62.test 14 := by decide +kernel
theorem stay_62_15 : fast62.test 15 := by decide +kernel
theorem stay_62_16 : fast62.test 16 := by decide +kernel
theorem stay_62_17 : fast62.test 17 := by decide +kernel
theorem stay_62_18 : fast62.test 18 := by decide +kernel
theorem stay_62_19 : fast62.test 19 := by decide +kernel
theorem stay_62_20 : fast62.test 20 := by decide +kernel
theorem stay_62_21 : fast62.test 21 := by decide +kernel

theorem checked62 : Certified caps62 := by
  refine ⟨lines62,idle62,vectors62,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps62.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_62_8,tag_62_9,tag_62_10,tag_62_11,tag_62_12,tag_62_13,tag_62_14,
      tag_62_15,tag_62_16,tag_62_17,tag_62_18,tag_62_19,tag_62_20,tag_62_21,by simp⟩
  · apply checkStay table62
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast62.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_62_8,stay_62_9,stay_62_10,stay_62_11,stay_62_12,stay_62_13,stay_62_14,
      stay_62_15,stay_62_16,stay_62_17,stay_62_18,stay_62_19,stay_62_20,stay_62_21,by simp⟩

#print axioms checked62
end Erdos151.Cap21.Limit.StepThree
