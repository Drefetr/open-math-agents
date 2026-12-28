import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle88 : plan88.idleLine := by decide +kernel
theorem lines88 : caps88.side := by decide +kernel
theorem vectors88 : plan88.vectors := by decide +kernel
theorem table88 : fast88.checked := by decide +kernel

theorem tag_88_8 : caps88.tagTest 8 := by decide +kernel
theorem tag_88_9 : caps88.tagTest 9 := by decide +kernel
theorem tag_88_10 : caps88.tagTest 10 := by decide +kernel
theorem tag_88_11 : caps88.tagTest 11 := by decide +kernel
theorem tag_88_12 : caps88.tagTest 12 := by decide +kernel
theorem tag_88_13 : caps88.tagTest 13 := by decide +kernel
theorem tag_88_14 : caps88.tagTest 14 := by decide +kernel
theorem tag_88_15 : caps88.tagTest 15 := by decide +kernel
theorem tag_88_16 : caps88.tagTest 16 := by decide +kernel
theorem tag_88_17 : caps88.tagTest 17 := by decide +kernel
theorem tag_88_18 : caps88.tagTest 18 := by decide +kernel
theorem tag_88_19 : caps88.tagTest 19 := by decide +kernel
theorem tag_88_20 : caps88.tagTest 20 := by decide +kernel
theorem tag_88_21 : caps88.tagTest 21 := by decide +kernel
theorem stay_88_8 : fast88.test 8 := by decide +kernel
theorem stay_88_9 : fast88.test 9 := by decide +kernel
theorem stay_88_10 : fast88.test 10 := by decide +kernel
theorem stay_88_11 : fast88.test 11 := by decide +kernel
theorem stay_88_12 : fast88.test 12 := by decide +kernel
theorem stay_88_13 : fast88.test 13 := by decide +kernel
theorem stay_88_14 : fast88.test 14 := by decide +kernel
theorem stay_88_15 : fast88.test 15 := by decide +kernel
theorem stay_88_16 : fast88.test 16 := by decide +kernel
theorem stay_88_17 : fast88.test 17 := by decide +kernel
theorem stay_88_18 : fast88.test 18 := by decide +kernel
theorem stay_88_19 : fast88.test 19 := by decide +kernel
theorem stay_88_20 : fast88.test 20 := by decide +kernel
theorem stay_88_21 : fast88.test 21 := by decide +kernel

theorem checked88 : Certified caps88 := by
  refine ⟨lines88,idle88,vectors88,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps88.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_88_8,tag_88_9,tag_88_10,tag_88_11,tag_88_12,tag_88_13,tag_88_14,
      tag_88_15,tag_88_16,tag_88_17,tag_88_18,tag_88_19,tag_88_20,tag_88_21,by simp⟩
  · apply checkStay table88
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast88.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_88_8,stay_88_9,stay_88_10,stay_88_11,stay_88_12,stay_88_13,stay_88_14,
      stay_88_15,stay_88_16,stay_88_17,stay_88_18,stay_88_19,stay_88_20,stay_88_21,by simp⟩

#print axioms checked88
end Erdos151.Cap21.Limit.StepFour
