import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle76 : plan76.idleLine := by decide +kernel
theorem lines76 : caps76.side := by decide +kernel
theorem vectors76 : plan76.vectors := by decide +kernel
theorem table76 : fast76.checked := by decide +kernel

theorem tag_76_8 : caps76.tagTest 8 := by decide +kernel
theorem tag_76_9 : caps76.tagTest 9 := by decide +kernel
theorem tag_76_10 : caps76.tagTest 10 := by decide +kernel
theorem tag_76_11 : caps76.tagTest 11 := by decide +kernel
theorem tag_76_12 : caps76.tagTest 12 := by decide +kernel
theorem tag_76_13 : caps76.tagTest 13 := by decide +kernel
theorem tag_76_14 : caps76.tagTest 14 := by decide +kernel
theorem tag_76_15 : caps76.tagTest 15 := by decide +kernel
theorem tag_76_16 : caps76.tagTest 16 := by decide +kernel
theorem tag_76_17 : caps76.tagTest 17 := by decide +kernel
theorem tag_76_18 : caps76.tagTest 18 := by decide +kernel
theorem tag_76_19 : caps76.tagTest 19 := by decide +kernel
theorem tag_76_20 : caps76.tagTest 20 := by decide +kernel
theorem tag_76_21 : caps76.tagTest 21 := by decide +kernel
theorem stay_76_8 : fast76.test 8 := by decide +kernel
theorem stay_76_9 : fast76.test 9 := by decide +kernel
theorem stay_76_10 : fast76.test 10 := by decide +kernel
theorem stay_76_11 : fast76.test 11 := by decide +kernel
theorem stay_76_12 : fast76.test 12 := by decide +kernel
theorem stay_76_13 : fast76.test 13 := by decide +kernel
theorem stay_76_14 : fast76.test 14 := by decide +kernel
theorem stay_76_15 : fast76.test 15 := by decide +kernel
theorem stay_76_16 : fast76.test 16 := by decide +kernel
theorem stay_76_17 : fast76.test 17 := by decide +kernel
theorem stay_76_18 : fast76.test 18 := by decide +kernel
theorem stay_76_19 : fast76.test 19 := by decide +kernel
theorem stay_76_20 : fast76.test 20 := by decide +kernel
theorem stay_76_21 : fast76.test 21 := by decide +kernel

theorem checked76 : Certified caps76 := by
  refine ⟨lines76,idle76,vectors76,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps76.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_76_8,tag_76_9,tag_76_10,tag_76_11,tag_76_12,tag_76_13,tag_76_14,
      tag_76_15,tag_76_16,tag_76_17,tag_76_18,tag_76_19,tag_76_20,tag_76_21,by simp⟩
  · apply checkStay table76
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast76.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_76_8,stay_76_9,stay_76_10,stay_76_11,stay_76_12,stay_76_13,stay_76_14,
      stay_76_15,stay_76_16,stay_76_17,stay_76_18,stay_76_19,stay_76_20,stay_76_21,by simp⟩

#print axioms checked76
end Erdos151.Cap21.Limit.StepFour
