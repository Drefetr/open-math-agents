import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle102 : plan102.idleLine := by decide +kernel
theorem lines102 : caps102.side := by decide +kernel
theorem vectors102 : plan102.vectors := by decide +kernel
theorem table102 : fast102.checked := by decide +kernel

theorem tag_102_8 : caps102.tagTest 8 := by decide +kernel
theorem tag_102_9 : caps102.tagTest 9 := by decide +kernel
theorem tag_102_10 : caps102.tagTest 10 := by decide +kernel
theorem tag_102_11 : caps102.tagTest 11 := by decide +kernel
theorem tag_102_12 : caps102.tagTest 12 := by decide +kernel
theorem tag_102_13 : caps102.tagTest 13 := by decide +kernel
theorem tag_102_14 : caps102.tagTest 14 := by decide +kernel
theorem tag_102_15 : caps102.tagTest 15 := by decide +kernel
theorem tag_102_16 : caps102.tagTest 16 := by decide +kernel
theorem tag_102_17 : caps102.tagTest 17 := by decide +kernel
theorem tag_102_18 : caps102.tagTest 18 := by decide +kernel
theorem tag_102_19 : caps102.tagTest 19 := by decide +kernel
theorem tag_102_20 : caps102.tagTest 20 := by decide +kernel
theorem tag_102_21 : caps102.tagTest 21 := by decide +kernel
theorem stay_102_8 : fast102.test 8 := by decide +kernel
theorem stay_102_9 : fast102.test 9 := by decide +kernel
theorem stay_102_10 : fast102.test 10 := by decide +kernel
theorem stay_102_11 : fast102.test 11 := by decide +kernel
theorem stay_102_12 : fast102.test 12 := by decide +kernel
theorem stay_102_13 : fast102.test 13 := by decide +kernel
theorem stay_102_14 : fast102.test 14 := by decide +kernel
theorem stay_102_15 : fast102.test 15 := by decide +kernel
theorem stay_102_16 : fast102.test 16 := by decide +kernel
theorem stay_102_17 : fast102.test 17 := by decide +kernel
theorem stay_102_18 : fast102.test 18 := by decide +kernel
theorem stay_102_19 : fast102.test 19 := by decide +kernel
theorem stay_102_20 : fast102.test 20 := by decide +kernel
theorem stay_102_21 : fast102.test 21 := by decide +kernel

theorem checked102 : Certified caps102 := by
  refine ⟨lines102,idle102,vectors102,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps102.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_102_8,tag_102_9,tag_102_10,tag_102_11,tag_102_12,tag_102_13,tag_102_14,
      tag_102_15,tag_102_16,tag_102_17,tag_102_18,tag_102_19,tag_102_20,tag_102_21,by simp⟩
  · apply checkStay table102
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast102.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_102_8,stay_102_9,stay_102_10,stay_102_11,stay_102_12,stay_102_13,stay_102_14,
      stay_102_15,stay_102_16,stay_102_17,stay_102_18,stay_102_19,stay_102_20,stay_102_21,by simp⟩

#print axioms checked102
end Erdos151.Cap21.Limit.StepFour
