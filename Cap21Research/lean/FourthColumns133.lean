import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle133 : plan133.idleLine := by decide +kernel
theorem lines133 : caps133.side := by decide +kernel
theorem vectors133 : plan133.vectors := by decide +kernel
theorem table133 : fast133.checked := by decide +kernel

theorem tag_133_8 : caps133.tagTest 8 := by decide +kernel
theorem tag_133_9 : caps133.tagTest 9 := by decide +kernel
theorem tag_133_10 : caps133.tagTest 10 := by decide +kernel
theorem tag_133_11 : caps133.tagTest 11 := by decide +kernel
theorem tag_133_12 : caps133.tagTest 12 := by decide +kernel
theorem tag_133_13 : caps133.tagTest 13 := by decide +kernel
theorem tag_133_14 : caps133.tagTest 14 := by decide +kernel
theorem tag_133_15 : caps133.tagTest 15 := by decide +kernel
theorem tag_133_16 : caps133.tagTest 16 := by decide +kernel
theorem tag_133_17 : caps133.tagTest 17 := by decide +kernel
theorem tag_133_18 : caps133.tagTest 18 := by decide +kernel
theorem tag_133_19 : caps133.tagTest 19 := by decide +kernel
theorem tag_133_20 : caps133.tagTest 20 := by decide +kernel
theorem tag_133_21 : caps133.tagTest 21 := by decide +kernel
theorem stay_133_8 : fast133.test 8 := by decide +kernel
theorem stay_133_9 : fast133.test 9 := by decide +kernel
theorem stay_133_10 : fast133.test 10 := by decide +kernel
theorem stay_133_11 : fast133.test 11 := by decide +kernel
theorem stay_133_12 : fast133.test 12 := by decide +kernel
theorem stay_133_13 : fast133.test 13 := by decide +kernel
theorem stay_133_14 : fast133.test 14 := by decide +kernel
theorem stay_133_15 : fast133.test 15 := by decide +kernel
theorem stay_133_16 : fast133.test 16 := by decide +kernel
theorem stay_133_17 : fast133.test 17 := by decide +kernel
theorem stay_133_18 : fast133.test 18 := by decide +kernel
theorem stay_133_19 : fast133.test 19 := by decide +kernel
theorem stay_133_20 : fast133.test 20 := by decide +kernel
theorem stay_133_21 : fast133.test 21 := by decide +kernel

theorem checked133 : Certified caps133 := by
  refine ⟨lines133,idle133,vectors133,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps133.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_133_8,tag_133_9,tag_133_10,tag_133_11,tag_133_12,tag_133_13,tag_133_14,
      tag_133_15,tag_133_16,tag_133_17,tag_133_18,tag_133_19,tag_133_20,tag_133_21,by simp⟩
  · apply checkStay table133
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast133.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_133_8,stay_133_9,stay_133_10,stay_133_11,stay_133_12,stay_133_13,stay_133_14,
      stay_133_15,stay_133_16,stay_133_17,stay_133_18,stay_133_19,stay_133_20,stay_133_21,by simp⟩

#print axioms checked133
end Erdos151.Cap21.Limit.StepFour
