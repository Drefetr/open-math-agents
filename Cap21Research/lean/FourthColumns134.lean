import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle134 : plan134.idleLine := by decide +kernel
theorem lines134 : caps134.side := by decide +kernel
theorem vectors134 : plan134.vectors := by decide +kernel
theorem table134 : fast134.checked := by decide +kernel

theorem tag_134_8 : caps134.tagTest 8 := by decide +kernel
theorem tag_134_9 : caps134.tagTest 9 := by decide +kernel
theorem tag_134_10 : caps134.tagTest 10 := by decide +kernel
theorem tag_134_11 : caps134.tagTest 11 := by decide +kernel
theorem tag_134_12 : caps134.tagTest 12 := by decide +kernel
theorem tag_134_13 : caps134.tagTest 13 := by decide +kernel
theorem tag_134_14 : caps134.tagTest 14 := by decide +kernel
theorem tag_134_15 : caps134.tagTest 15 := by decide +kernel
theorem tag_134_16 : caps134.tagTest 16 := by decide +kernel
theorem tag_134_17 : caps134.tagTest 17 := by decide +kernel
theorem tag_134_18 : caps134.tagTest 18 := by decide +kernel
theorem tag_134_19 : caps134.tagTest 19 := by decide +kernel
theorem tag_134_20 : caps134.tagTest 20 := by decide +kernel
theorem tag_134_21 : caps134.tagTest 21 := by decide +kernel
theorem stay_134_8 : fast134.test 8 := by decide +kernel
theorem stay_134_9 : fast134.test 9 := by decide +kernel
theorem stay_134_10 : fast134.test 10 := by decide +kernel
theorem stay_134_11 : fast134.test 11 := by decide +kernel
theorem stay_134_12 : fast134.test 12 := by decide +kernel
theorem stay_134_13 : fast134.test 13 := by decide +kernel
theorem stay_134_14 : fast134.test 14 := by decide +kernel
theorem stay_134_15 : fast134.test 15 := by decide +kernel
theorem stay_134_16 : fast134.test 16 := by decide +kernel
theorem stay_134_17 : fast134.test 17 := by decide +kernel
theorem stay_134_18 : fast134.test 18 := by decide +kernel
theorem stay_134_19 : fast134.test 19 := by decide +kernel
theorem stay_134_20 : fast134.test 20 := by decide +kernel
theorem stay_134_21 : fast134.test 21 := by decide +kernel

theorem checked134 : Certified caps134 := by
  refine ⟨lines134,idle134,vectors134,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps134.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_134_8,tag_134_9,tag_134_10,tag_134_11,tag_134_12,tag_134_13,tag_134_14,
      tag_134_15,tag_134_16,tag_134_17,tag_134_18,tag_134_19,tag_134_20,tag_134_21,by simp⟩
  · apply checkStay table134
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast134.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_134_8,stay_134_9,stay_134_10,stay_134_11,stay_134_12,stay_134_13,stay_134_14,
      stay_134_15,stay_134_16,stay_134_17,stay_134_18,stay_134_19,stay_134_20,stay_134_21,by simp⟩

#print axioms checked134
end Erdos151.Cap21.Limit.StepFour
