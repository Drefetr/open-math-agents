import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle131 : plan131.idleLine := by decide +kernel
theorem lines131 : caps131.side := by decide +kernel
theorem vectors131 : plan131.vectors := by decide +kernel
theorem table131 : fast131.checked := by decide +kernel

theorem tag_131_8 : caps131.tagTest 8 := by decide +kernel
theorem tag_131_9 : caps131.tagTest 9 := by decide +kernel
theorem tag_131_10 : caps131.tagTest 10 := by decide +kernel
theorem tag_131_11 : caps131.tagTest 11 := by decide +kernel
theorem tag_131_12 : caps131.tagTest 12 := by decide +kernel
theorem tag_131_13 : caps131.tagTest 13 := by decide +kernel
theorem tag_131_14 : caps131.tagTest 14 := by decide +kernel
theorem tag_131_15 : caps131.tagTest 15 := by decide +kernel
theorem tag_131_16 : caps131.tagTest 16 := by decide +kernel
theorem tag_131_17 : caps131.tagTest 17 := by decide +kernel
theorem tag_131_18 : caps131.tagTest 18 := by decide +kernel
theorem tag_131_19 : caps131.tagTest 19 := by decide +kernel
theorem tag_131_20 : caps131.tagTest 20 := by decide +kernel
theorem tag_131_21 : caps131.tagTest 21 := by decide +kernel
theorem stay_131_8 : fast131.test 8 := by decide +kernel
theorem stay_131_9 : fast131.test 9 := by decide +kernel
theorem stay_131_10 : fast131.test 10 := by decide +kernel
theorem stay_131_11 : fast131.test 11 := by decide +kernel
theorem stay_131_12 : fast131.test 12 := by decide +kernel
theorem stay_131_13 : fast131.test 13 := by decide +kernel
theorem stay_131_14 : fast131.test 14 := by decide +kernel
theorem stay_131_15 : fast131.test 15 := by decide +kernel
theorem stay_131_16 : fast131.test 16 := by decide +kernel
theorem stay_131_17 : fast131.test 17 := by decide +kernel
theorem stay_131_18 : fast131.test 18 := by decide +kernel
theorem stay_131_19 : fast131.test 19 := by decide +kernel
theorem stay_131_20 : fast131.test 20 := by decide +kernel
theorem stay_131_21 : fast131.test 21 := by decide +kernel

theorem checked131 : Certified caps131 := by
  refine ⟨lines131,idle131,vectors131,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps131.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_131_8,tag_131_9,tag_131_10,tag_131_11,tag_131_12,tag_131_13,tag_131_14,
      tag_131_15,tag_131_16,tag_131_17,tag_131_18,tag_131_19,tag_131_20,tag_131_21,by simp⟩
  · apply checkStay table131
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast131.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_131_8,stay_131_9,stay_131_10,stay_131_11,stay_131_12,stay_131_13,stay_131_14,
      stay_131_15,stay_131_16,stay_131_17,stay_131_18,stay_131_19,stay_131_20,stay_131_21,by simp⟩

#print axioms checked131
end Erdos151.Cap21.Limit.StepFour
