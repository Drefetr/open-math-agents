import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle109 : plan109.idleLine := by decide +kernel
theorem lines109 : caps109.side := by decide +kernel
theorem vectors109 : plan109.vectors := by decide +kernel
theorem table109 : fast109.checked := by decide +kernel

theorem tag_109_8 : caps109.tagTest 8 := by decide +kernel
theorem tag_109_9 : caps109.tagTest 9 := by decide +kernel
theorem tag_109_10 : caps109.tagTest 10 := by decide +kernel
theorem tag_109_11 : caps109.tagTest 11 := by decide +kernel
theorem tag_109_12 : caps109.tagTest 12 := by decide +kernel
theorem tag_109_13 : caps109.tagTest 13 := by decide +kernel
theorem tag_109_14 : caps109.tagTest 14 := by decide +kernel
theorem tag_109_15 : caps109.tagTest 15 := by decide +kernel
theorem tag_109_16 : caps109.tagTest 16 := by decide +kernel
theorem tag_109_17 : caps109.tagTest 17 := by decide +kernel
theorem tag_109_18 : caps109.tagTest 18 := by decide +kernel
theorem tag_109_19 : caps109.tagTest 19 := by decide +kernel
theorem tag_109_20 : caps109.tagTest 20 := by decide +kernel
theorem tag_109_21 : caps109.tagTest 21 := by decide +kernel
theorem stay_109_8 : fast109.test 8 := by decide +kernel
theorem stay_109_9 : fast109.test 9 := by decide +kernel
theorem stay_109_10 : fast109.test 10 := by decide +kernel
theorem stay_109_11 : fast109.test 11 := by decide +kernel
theorem stay_109_12 : fast109.test 12 := by decide +kernel
theorem stay_109_13 : fast109.test 13 := by decide +kernel
theorem stay_109_14 : fast109.test 14 := by decide +kernel
theorem stay_109_15 : fast109.test 15 := by decide +kernel
theorem stay_109_16 : fast109.test 16 := by decide +kernel
theorem stay_109_17 : fast109.test 17 := by decide +kernel
theorem stay_109_18 : fast109.test 18 := by decide +kernel
theorem stay_109_19 : fast109.test 19 := by decide +kernel
theorem stay_109_20 : fast109.test 20 := by decide +kernel
theorem stay_109_21 : fast109.test 21 := by decide +kernel

theorem checked109 : Certified caps109 := by
  refine ⟨lines109,idle109,vectors109,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps109.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_109_8,tag_109_9,tag_109_10,tag_109_11,tag_109_12,tag_109_13,tag_109_14,
      tag_109_15,tag_109_16,tag_109_17,tag_109_18,tag_109_19,tag_109_20,tag_109_21,by simp⟩
  · apply checkStay table109
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast109.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_109_8,stay_109_9,stay_109_10,stay_109_11,stay_109_12,stay_109_13,stay_109_14,
      stay_109_15,stay_109_16,stay_109_17,stay_109_18,stay_109_19,stay_109_20,stay_109_21,by simp⟩

#print axioms checked109
end Erdos151.Cap21.Limit.StepFour
