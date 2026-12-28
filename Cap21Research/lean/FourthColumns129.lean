import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle129 : plan129.idleLine := by decide +kernel
theorem lines129 : caps129.side := by decide +kernel
theorem vectors129 : plan129.vectors := by decide +kernel
theorem table129 : fast129.checked := by decide +kernel

theorem tag_129_8 : caps129.tagTest 8 := by decide +kernel
theorem tag_129_9 : caps129.tagTest 9 := by decide +kernel
theorem tag_129_10 : caps129.tagTest 10 := by decide +kernel
theorem tag_129_11 : caps129.tagTest 11 := by decide +kernel
theorem tag_129_12 : caps129.tagTest 12 := by decide +kernel
theorem tag_129_13 : caps129.tagTest 13 := by decide +kernel
theorem tag_129_14 : caps129.tagTest 14 := by decide +kernel
theorem tag_129_15 : caps129.tagTest 15 := by decide +kernel
theorem tag_129_16 : caps129.tagTest 16 := by decide +kernel
theorem tag_129_17 : caps129.tagTest 17 := by decide +kernel
theorem tag_129_18 : caps129.tagTest 18 := by decide +kernel
theorem tag_129_19 : caps129.tagTest 19 := by decide +kernel
theorem tag_129_20 : caps129.tagTest 20 := by decide +kernel
theorem tag_129_21 : caps129.tagTest 21 := by decide +kernel
theorem stay_129_8 : fast129.test 8 := by decide +kernel
theorem stay_129_9 : fast129.test 9 := by decide +kernel
theorem stay_129_10 : fast129.test 10 := by decide +kernel
theorem stay_129_11 : fast129.test 11 := by decide +kernel
theorem stay_129_12 : fast129.test 12 := by decide +kernel
theorem stay_129_13 : fast129.test 13 := by decide +kernel
theorem stay_129_14 : fast129.test 14 := by decide +kernel
theorem stay_129_15 : fast129.test 15 := by decide +kernel
theorem stay_129_16 : fast129.test 16 := by decide +kernel
theorem stay_129_17 : fast129.test 17 := by decide +kernel
theorem stay_129_18 : fast129.test 18 := by decide +kernel
theorem stay_129_19 : fast129.test 19 := by decide +kernel
theorem stay_129_20 : fast129.test 20 := by decide +kernel
theorem stay_129_21 : fast129.test 21 := by decide +kernel

theorem checked129 : Certified caps129 := by
  refine ⟨lines129,idle129,vectors129,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps129.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_129_8,tag_129_9,tag_129_10,tag_129_11,tag_129_12,tag_129_13,tag_129_14,
      tag_129_15,tag_129_16,tag_129_17,tag_129_18,tag_129_19,tag_129_20,tag_129_21,by simp⟩
  · apply checkStay table129
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast129.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_129_8,stay_129_9,stay_129_10,stay_129_11,stay_129_12,stay_129_13,stay_129_14,
      stay_129_15,stay_129_16,stay_129_17,stay_129_18,stay_129_19,stay_129_20,stay_129_21,by simp⟩

#print axioms checked129
end Erdos151.Cap21.Limit.StepFour
