import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle136 : plan136.idleLine := by decide +kernel
theorem lines136 : caps136.side := by decide +kernel
theorem vectors136 : plan136.vectors := by decide +kernel
theorem table136 : fast136.checked := by decide +kernel

theorem tag_136_8 : caps136.tagTest 8 := by decide +kernel
theorem tag_136_9 : caps136.tagTest 9 := by decide +kernel
theorem tag_136_10 : caps136.tagTest 10 := by decide +kernel
theorem tag_136_11 : caps136.tagTest 11 := by decide +kernel
theorem tag_136_12 : caps136.tagTest 12 := by decide +kernel
theorem tag_136_13 : caps136.tagTest 13 := by decide +kernel
theorem tag_136_14 : caps136.tagTest 14 := by decide +kernel
theorem tag_136_15 : caps136.tagTest 15 := by decide +kernel
theorem tag_136_16 : caps136.tagTest 16 := by decide +kernel
theorem tag_136_17 : caps136.tagTest 17 := by decide +kernel
theorem tag_136_18 : caps136.tagTest 18 := by decide +kernel
theorem tag_136_19 : caps136.tagTest 19 := by decide +kernel
theorem tag_136_20 : caps136.tagTest 20 := by decide +kernel
theorem tag_136_21 : caps136.tagTest 21 := by decide +kernel
theorem stay_136_8 : fast136.test 8 := by decide +kernel
theorem stay_136_9 : fast136.test 9 := by decide +kernel
theorem stay_136_10 : fast136.test 10 := by decide +kernel
theorem stay_136_11 : fast136.test 11 := by decide +kernel
theorem stay_136_12 : fast136.test 12 := by decide +kernel
theorem stay_136_13 : fast136.test 13 := by decide +kernel
theorem stay_136_14 : fast136.test 14 := by decide +kernel
theorem stay_136_15 : fast136.test 15 := by decide +kernel
theorem stay_136_16 : fast136.test 16 := by decide +kernel
theorem stay_136_17 : fast136.test 17 := by decide +kernel
theorem stay_136_18 : fast136.test 18 := by decide +kernel
theorem stay_136_19 : fast136.test 19 := by decide +kernel
theorem stay_136_20 : fast136.test 20 := by decide +kernel
theorem stay_136_21 : fast136.test 21 := by decide +kernel

theorem checked136 : Certified caps136 := by
  refine ⟨lines136,idle136,vectors136,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps136.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_136_8,tag_136_9,tag_136_10,tag_136_11,tag_136_12,tag_136_13,tag_136_14,
      tag_136_15,tag_136_16,tag_136_17,tag_136_18,tag_136_19,tag_136_20,tag_136_21,by simp⟩
  · apply checkStay table136
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast136.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_136_8,stay_136_9,stay_136_10,stay_136_11,stay_136_12,stay_136_13,stay_136_14,
      stay_136_15,stay_136_16,stay_136_17,stay_136_18,stay_136_19,stay_136_20,stay_136_21,by simp⟩

#print axioms checked136
end Erdos151.Cap21.Limit.StepFour
