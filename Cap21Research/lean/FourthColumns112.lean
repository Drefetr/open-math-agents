import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle112 : plan112.idleLine := by decide +kernel
theorem lines112 : caps112.side := by decide +kernel
theorem vectors112 : plan112.vectors := by decide +kernel
theorem table112 : fast112.checked := by decide +kernel

theorem tag_112_8 : caps112.tagTest 8 := by decide +kernel
theorem tag_112_9 : caps112.tagTest 9 := by decide +kernel
theorem tag_112_10 : caps112.tagTest 10 := by decide +kernel
theorem tag_112_11 : caps112.tagTest 11 := by decide +kernel
theorem tag_112_12 : caps112.tagTest 12 := by decide +kernel
theorem tag_112_13 : caps112.tagTest 13 := by decide +kernel
theorem tag_112_14 : caps112.tagTest 14 := by decide +kernel
theorem tag_112_15 : caps112.tagTest 15 := by decide +kernel
theorem tag_112_16 : caps112.tagTest 16 := by decide +kernel
theorem tag_112_17 : caps112.tagTest 17 := by decide +kernel
theorem tag_112_18 : caps112.tagTest 18 := by decide +kernel
theorem tag_112_19 : caps112.tagTest 19 := by decide +kernel
theorem tag_112_20 : caps112.tagTest 20 := by decide +kernel
theorem tag_112_21 : caps112.tagTest 21 := by decide +kernel
theorem stay_112_8 : fast112.test 8 := by decide +kernel
theorem stay_112_9 : fast112.test 9 := by decide +kernel
theorem stay_112_10 : fast112.test 10 := by decide +kernel
theorem stay_112_11 : fast112.test 11 := by decide +kernel
theorem stay_112_12 : fast112.test 12 := by decide +kernel
theorem stay_112_13 : fast112.test 13 := by decide +kernel
theorem stay_112_14 : fast112.test 14 := by decide +kernel
theorem stay_112_15 : fast112.test 15 := by decide +kernel
theorem stay_112_16 : fast112.test 16 := by decide +kernel
theorem stay_112_17 : fast112.test 17 := by decide +kernel
theorem stay_112_18 : fast112.test 18 := by decide +kernel
theorem stay_112_19 : fast112.test 19 := by decide +kernel
theorem stay_112_20 : fast112.test 20 := by decide +kernel
theorem stay_112_21 : fast112.test 21 := by decide +kernel

theorem checked112 : Certified caps112 := by
  refine ⟨lines112,idle112,vectors112,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps112.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_112_8,tag_112_9,tag_112_10,tag_112_11,tag_112_12,tag_112_13,tag_112_14,
      tag_112_15,tag_112_16,tag_112_17,tag_112_18,tag_112_19,tag_112_20,tag_112_21,by simp⟩
  · apply checkStay table112
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast112.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_112_8,stay_112_9,stay_112_10,stay_112_11,stay_112_12,stay_112_13,stay_112_14,
      stay_112_15,stay_112_16,stay_112_17,stay_112_18,stay_112_19,stay_112_20,stay_112_21,by simp⟩

#print axioms checked112
end Erdos151.Cap21.Limit.StepFour
