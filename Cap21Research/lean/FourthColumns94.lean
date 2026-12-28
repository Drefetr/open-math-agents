import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle94 : plan94.idleLine := by decide +kernel
theorem lines94 : caps94.side := by decide +kernel
theorem vectors94 : plan94.vectors := by decide +kernel
theorem table94 : fast94.checked := by decide +kernel

theorem tag_94_8 : caps94.tagTest 8 := by decide +kernel
theorem tag_94_9 : caps94.tagTest 9 := by decide +kernel
theorem tag_94_10 : caps94.tagTest 10 := by decide +kernel
theorem tag_94_11 : caps94.tagTest 11 := by decide +kernel
theorem tag_94_12 : caps94.tagTest 12 := by decide +kernel
theorem tag_94_13 : caps94.tagTest 13 := by decide +kernel
theorem tag_94_14 : caps94.tagTest 14 := by decide +kernel
theorem tag_94_15 : caps94.tagTest 15 := by decide +kernel
theorem tag_94_16 : caps94.tagTest 16 := by decide +kernel
theorem tag_94_17 : caps94.tagTest 17 := by decide +kernel
theorem tag_94_18 : caps94.tagTest 18 := by decide +kernel
theorem tag_94_19 : caps94.tagTest 19 := by decide +kernel
theorem tag_94_20 : caps94.tagTest 20 := by decide +kernel
theorem tag_94_21 : caps94.tagTest 21 := by decide +kernel
theorem stay_94_8 : fast94.test 8 := by decide +kernel
theorem stay_94_9 : fast94.test 9 := by decide +kernel
theorem stay_94_10 : fast94.test 10 := by decide +kernel
theorem stay_94_11 : fast94.test 11 := by decide +kernel
theorem stay_94_12 : fast94.test 12 := by decide +kernel
theorem stay_94_13 : fast94.test 13 := by decide +kernel
theorem stay_94_14 : fast94.test 14 := by decide +kernel
theorem stay_94_15 : fast94.test 15 := by decide +kernel
theorem stay_94_16 : fast94.test 16 := by decide +kernel
theorem stay_94_17 : fast94.test 17 := by decide +kernel
theorem stay_94_18 : fast94.test 18 := by decide +kernel
theorem stay_94_19 : fast94.test 19 := by decide +kernel
theorem stay_94_20 : fast94.test 20 := by decide +kernel
theorem stay_94_21 : fast94.test 21 := by decide +kernel

theorem checked94 : Certified caps94 := by
  refine ⟨lines94,idle94,vectors94,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps94.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_94_8,tag_94_9,tag_94_10,tag_94_11,tag_94_12,tag_94_13,tag_94_14,
      tag_94_15,tag_94_16,tag_94_17,tag_94_18,tag_94_19,tag_94_20,tag_94_21,by simp⟩
  · apply checkStay table94
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast94.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_94_8,stay_94_9,stay_94_10,stay_94_11,stay_94_12,stay_94_13,stay_94_14,
      stay_94_15,stay_94_16,stay_94_17,stay_94_18,stay_94_19,stay_94_20,stay_94_21,by simp⟩

#print axioms checked94
end Erdos151.Cap21.Limit.StepFour
