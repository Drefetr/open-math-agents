import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle78 : plan78.idleLine := by decide +kernel
theorem lines78 : caps78.side := by decide +kernel
theorem vectors78 : plan78.vectors := by decide +kernel
theorem table78 : fast78.checked := by decide +kernel

theorem tag_78_8 : caps78.tagTest 8 := by decide +kernel
theorem tag_78_9 : caps78.tagTest 9 := by decide +kernel
theorem tag_78_10 : caps78.tagTest 10 := by decide +kernel
theorem tag_78_11 : caps78.tagTest 11 := by decide +kernel
theorem tag_78_12 : caps78.tagTest 12 := by decide +kernel
theorem tag_78_13 : caps78.tagTest 13 := by decide +kernel
theorem tag_78_14 : caps78.tagTest 14 := by decide +kernel
theorem tag_78_15 : caps78.tagTest 15 := by decide +kernel
theorem tag_78_16 : caps78.tagTest 16 := by decide +kernel
theorem tag_78_17 : caps78.tagTest 17 := by decide +kernel
theorem tag_78_18 : caps78.tagTest 18 := by decide +kernel
theorem tag_78_19 : caps78.tagTest 19 := by decide +kernel
theorem tag_78_20 : caps78.tagTest 20 := by decide +kernel
theorem tag_78_21 : caps78.tagTest 21 := by decide +kernel
theorem stay_78_8 : fast78.test 8 := by decide +kernel
theorem stay_78_9 : fast78.test 9 := by decide +kernel
theorem stay_78_10 : fast78.test 10 := by decide +kernel
theorem stay_78_11 : fast78.test 11 := by decide +kernel
theorem stay_78_12 : fast78.test 12 := by decide +kernel
theorem stay_78_13 : fast78.test 13 := by decide +kernel
theorem stay_78_14 : fast78.test 14 := by decide +kernel
theorem stay_78_15 : fast78.test 15 := by decide +kernel
theorem stay_78_16 : fast78.test 16 := by decide +kernel
theorem stay_78_17 : fast78.test 17 := by decide +kernel
theorem stay_78_18 : fast78.test 18 := by decide +kernel
theorem stay_78_19 : fast78.test 19 := by decide +kernel
theorem stay_78_20 : fast78.test 20 := by decide +kernel
theorem stay_78_21 : fast78.test 21 := by decide +kernel

theorem checked78 : Certified caps78 := by
  refine ⟨lines78,idle78,vectors78,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps78.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_78_8,tag_78_9,tag_78_10,tag_78_11,tag_78_12,tag_78_13,tag_78_14,
      tag_78_15,tag_78_16,tag_78_17,tag_78_18,tag_78_19,tag_78_20,tag_78_21,by simp⟩
  · apply checkStay table78
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast78.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_78_8,stay_78_9,stay_78_10,stay_78_11,stay_78_12,stay_78_13,stay_78_14,
      stay_78_15,stay_78_16,stay_78_17,stay_78_18,stay_78_19,stay_78_20,stay_78_21,by simp⟩

#print axioms checked78
end Erdos151.Cap21.Limit.StepFour
