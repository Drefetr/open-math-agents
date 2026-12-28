import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle124 : plan124.idleLine := by decide +kernel
theorem lines124 : caps124.side := by decide +kernel
theorem vectors124 : plan124.vectors := by decide +kernel
theorem table124 : fast124.checked := by decide +kernel

theorem tag_124_8 : caps124.tagTest 8 := by decide +kernel
theorem tag_124_9 : caps124.tagTest 9 := by decide +kernel
theorem tag_124_10 : caps124.tagTest 10 := by decide +kernel
theorem tag_124_11 : caps124.tagTest 11 := by decide +kernel
theorem tag_124_12 : caps124.tagTest 12 := by decide +kernel
theorem tag_124_13 : caps124.tagTest 13 := by decide +kernel
theorem tag_124_14 : caps124.tagTest 14 := by decide +kernel
theorem tag_124_15 : caps124.tagTest 15 := by decide +kernel
theorem tag_124_16 : caps124.tagTest 16 := by decide +kernel
theorem tag_124_17 : caps124.tagTest 17 := by decide +kernel
theorem tag_124_18 : caps124.tagTest 18 := by decide +kernel
theorem tag_124_19 : caps124.tagTest 19 := by decide +kernel
theorem tag_124_20 : caps124.tagTest 20 := by decide +kernel
theorem tag_124_21 : caps124.tagTest 21 := by decide +kernel
theorem stay_124_8 : fast124.test 8 := by decide +kernel
theorem stay_124_9 : fast124.test 9 := by decide +kernel
theorem stay_124_10 : fast124.test 10 := by decide +kernel
theorem stay_124_11 : fast124.test 11 := by decide +kernel
theorem stay_124_12 : fast124.test 12 := by decide +kernel
theorem stay_124_13 : fast124.test 13 := by decide +kernel
theorem stay_124_14 : fast124.test 14 := by decide +kernel
theorem stay_124_15 : fast124.test 15 := by decide +kernel
theorem stay_124_16 : fast124.test 16 := by decide +kernel
theorem stay_124_17 : fast124.test 17 := by decide +kernel
theorem stay_124_18 : fast124.test 18 := by decide +kernel
theorem stay_124_19 : fast124.test 19 := by decide +kernel
theorem stay_124_20 : fast124.test 20 := by decide +kernel
theorem stay_124_21 : fast124.test 21 := by decide +kernel

theorem checked124 : Certified caps124 := by
  refine ⟨lines124,idle124,vectors124,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps124.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_124_8,tag_124_9,tag_124_10,tag_124_11,tag_124_12,tag_124_13,tag_124_14,
      tag_124_15,tag_124_16,tag_124_17,tag_124_18,tag_124_19,tag_124_20,tag_124_21,by simp⟩
  · apply checkStay table124
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast124.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_124_8,stay_124_9,stay_124_10,stay_124_11,stay_124_12,stay_124_13,stay_124_14,
      stay_124_15,stay_124_16,stay_124_17,stay_124_18,stay_124_19,stay_124_20,stay_124_21,by simp⟩

#print axioms checked124
end Erdos151.Cap21.Limit.StepFour
