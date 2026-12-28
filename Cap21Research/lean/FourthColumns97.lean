import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle97 : plan97.idleLine := by decide +kernel
theorem lines97 : caps97.side := by decide +kernel
theorem vectors97 : plan97.vectors := by decide +kernel
theorem table97 : fast97.checked := by decide +kernel

theorem tag_97_8 : caps97.tagTest 8 := by decide +kernel
theorem tag_97_9 : caps97.tagTest 9 := by decide +kernel
theorem tag_97_10 : caps97.tagTest 10 := by decide +kernel
theorem tag_97_11 : caps97.tagTest 11 := by decide +kernel
theorem tag_97_12 : caps97.tagTest 12 := by decide +kernel
theorem tag_97_13 : caps97.tagTest 13 := by decide +kernel
theorem tag_97_14 : caps97.tagTest 14 := by decide +kernel
theorem tag_97_15 : caps97.tagTest 15 := by decide +kernel
theorem tag_97_16 : caps97.tagTest 16 := by decide +kernel
theorem tag_97_17 : caps97.tagTest 17 := by decide +kernel
theorem tag_97_18 : caps97.tagTest 18 := by decide +kernel
theorem tag_97_19 : caps97.tagTest 19 := by decide +kernel
theorem tag_97_20 : caps97.tagTest 20 := by decide +kernel
theorem tag_97_21 : caps97.tagTest 21 := by decide +kernel
theorem stay_97_8 : fast97.test 8 := by decide +kernel
theorem stay_97_9 : fast97.test 9 := by decide +kernel
theorem stay_97_10 : fast97.test 10 := by decide +kernel
theorem stay_97_11 : fast97.test 11 := by decide +kernel
theorem stay_97_12 : fast97.test 12 := by decide +kernel
theorem stay_97_13 : fast97.test 13 := by decide +kernel
theorem stay_97_14 : fast97.test 14 := by decide +kernel
theorem stay_97_15 : fast97.test 15 := by decide +kernel
theorem stay_97_16 : fast97.test 16 := by decide +kernel
theorem stay_97_17 : fast97.test 17 := by decide +kernel
theorem stay_97_18 : fast97.test 18 := by decide +kernel
theorem stay_97_19 : fast97.test 19 := by decide +kernel
theorem stay_97_20 : fast97.test 20 := by decide +kernel
theorem stay_97_21 : fast97.test 21 := by decide +kernel

theorem checked97 : Certified caps97 := by
  refine ⟨lines97,idle97,vectors97,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps97.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_97_8,tag_97_9,tag_97_10,tag_97_11,tag_97_12,tag_97_13,tag_97_14,
      tag_97_15,tag_97_16,tag_97_17,tag_97_18,tag_97_19,tag_97_20,tag_97_21,by simp⟩
  · apply checkStay table97
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast97.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_97_8,stay_97_9,stay_97_10,stay_97_11,stay_97_12,stay_97_13,stay_97_14,
      stay_97_15,stay_97_16,stay_97_17,stay_97_18,stay_97_19,stay_97_20,stay_97_21,by simp⟩

#print axioms checked97
end Erdos151.Cap21.Limit.StepFour
