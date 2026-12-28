import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle86 : plan86.idleLine := by decide +kernel
theorem lines86 : caps86.side := by decide +kernel
theorem vectors86 : plan86.vectors := by decide +kernel
theorem table86 : fast86.checked := by decide +kernel

theorem tag_86_8 : caps86.tagTest 8 := by decide +kernel
theorem tag_86_9 : caps86.tagTest 9 := by decide +kernel
theorem tag_86_10 : caps86.tagTest 10 := by decide +kernel
theorem tag_86_11 : caps86.tagTest 11 := by decide +kernel
theorem tag_86_12 : caps86.tagTest 12 := by decide +kernel
theorem tag_86_13 : caps86.tagTest 13 := by decide +kernel
theorem tag_86_14 : caps86.tagTest 14 := by decide +kernel
theorem tag_86_15 : caps86.tagTest 15 := by decide +kernel
theorem tag_86_16 : caps86.tagTest 16 := by decide +kernel
theorem tag_86_17 : caps86.tagTest 17 := by decide +kernel
theorem tag_86_18 : caps86.tagTest 18 := by decide +kernel
theorem tag_86_19 : caps86.tagTest 19 := by decide +kernel
theorem tag_86_20 : caps86.tagTest 20 := by decide +kernel
theorem tag_86_21 : caps86.tagTest 21 := by decide +kernel
theorem stay_86_8 : fast86.test 8 := by decide +kernel
theorem stay_86_9 : fast86.test 9 := by decide +kernel
theorem stay_86_10 : fast86.test 10 := by decide +kernel
theorem stay_86_11 : fast86.test 11 := by decide +kernel
theorem stay_86_12 : fast86.test 12 := by decide +kernel
theorem stay_86_13 : fast86.test 13 := by decide +kernel
theorem stay_86_14 : fast86.test 14 := by decide +kernel
theorem stay_86_15 : fast86.test 15 := by decide +kernel
theorem stay_86_16 : fast86.test 16 := by decide +kernel
theorem stay_86_17 : fast86.test 17 := by decide +kernel
theorem stay_86_18 : fast86.test 18 := by decide +kernel
theorem stay_86_19 : fast86.test 19 := by decide +kernel
theorem stay_86_20 : fast86.test 20 := by decide +kernel
theorem stay_86_21 : fast86.test 21 := by decide +kernel

theorem checked86 : Certified caps86 := by
  refine ⟨lines86,idle86,vectors86,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps86.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_86_8,tag_86_9,tag_86_10,tag_86_11,tag_86_12,tag_86_13,tag_86_14,
      tag_86_15,tag_86_16,tag_86_17,tag_86_18,tag_86_19,tag_86_20,tag_86_21,by simp⟩
  · apply checkStay table86
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast86.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_86_8,stay_86_9,stay_86_10,stay_86_11,stay_86_12,stay_86_13,stay_86_14,
      stay_86_15,stay_86_16,stay_86_17,stay_86_18,stay_86_19,stay_86_20,stay_86_21,by simp⟩

#print axioms checked86
end Erdos151.Cap21.Limit.StepFour
