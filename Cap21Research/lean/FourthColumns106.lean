import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle106 : plan106.idleLine := by decide +kernel
theorem lines106 : caps106.side := by decide +kernel
theorem vectors106 : plan106.vectors := by decide +kernel
theorem table106 : fast106.checked := by decide +kernel

theorem tag_106_8 : caps106.tagTest 8 := by decide +kernel
theorem tag_106_9 : caps106.tagTest 9 := by decide +kernel
theorem tag_106_10 : caps106.tagTest 10 := by decide +kernel
theorem tag_106_11 : caps106.tagTest 11 := by decide +kernel
theorem tag_106_12 : caps106.tagTest 12 := by decide +kernel
theorem tag_106_13 : caps106.tagTest 13 := by decide +kernel
theorem tag_106_14 : caps106.tagTest 14 := by decide +kernel
theorem tag_106_15 : caps106.tagTest 15 := by decide +kernel
theorem tag_106_16 : caps106.tagTest 16 := by decide +kernel
theorem tag_106_17 : caps106.tagTest 17 := by decide +kernel
theorem tag_106_18 : caps106.tagTest 18 := by decide +kernel
theorem tag_106_19 : caps106.tagTest 19 := by decide +kernel
theorem tag_106_20 : caps106.tagTest 20 := by decide +kernel
theorem tag_106_21 : caps106.tagTest 21 := by decide +kernel
theorem stay_106_8 : fast106.test 8 := by decide +kernel
theorem stay_106_9 : fast106.test 9 := by decide +kernel
theorem stay_106_10 : fast106.test 10 := by decide +kernel
theorem stay_106_11 : fast106.test 11 := by decide +kernel
theorem stay_106_12 : fast106.test 12 := by decide +kernel
theorem stay_106_13 : fast106.test 13 := by decide +kernel
theorem stay_106_14 : fast106.test 14 := by decide +kernel
theorem stay_106_15 : fast106.test 15 := by decide +kernel
theorem stay_106_16 : fast106.test 16 := by decide +kernel
theorem stay_106_17 : fast106.test 17 := by decide +kernel
theorem stay_106_18 : fast106.test 18 := by decide +kernel
theorem stay_106_19 : fast106.test 19 := by decide +kernel
theorem stay_106_20 : fast106.test 20 := by decide +kernel
theorem stay_106_21 : fast106.test 21 := by decide +kernel

theorem checked106 : Certified caps106 := by
  refine ⟨lines106,idle106,vectors106,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps106.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_106_8,tag_106_9,tag_106_10,tag_106_11,tag_106_12,tag_106_13,tag_106_14,
      tag_106_15,tag_106_16,tag_106_17,tag_106_18,tag_106_19,tag_106_20,tag_106_21,by simp⟩
  · apply checkStay table106
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast106.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_106_8,stay_106_9,stay_106_10,stay_106_11,stay_106_12,stay_106_13,stay_106_14,
      stay_106_15,stay_106_16,stay_106_17,stay_106_18,stay_106_19,stay_106_20,stay_106_21,by simp⟩

#print axioms checked106
end Erdos151.Cap21.Limit.StepFour
