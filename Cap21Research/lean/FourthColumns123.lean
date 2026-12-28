import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle123 : plan123.idleLine := by decide +kernel
theorem lines123 : caps123.side := by decide +kernel
theorem vectors123 : plan123.vectors := by decide +kernel
theorem table123 : fast123.checked := by decide +kernel

theorem tag_123_8 : caps123.tagTest 8 := by decide +kernel
theorem tag_123_9 : caps123.tagTest 9 := by decide +kernel
theorem tag_123_10 : caps123.tagTest 10 := by decide +kernel
theorem tag_123_11 : caps123.tagTest 11 := by decide +kernel
theorem tag_123_12 : caps123.tagTest 12 := by decide +kernel
theorem tag_123_13 : caps123.tagTest 13 := by decide +kernel
theorem tag_123_14 : caps123.tagTest 14 := by decide +kernel
theorem tag_123_15 : caps123.tagTest 15 := by decide +kernel
theorem tag_123_16 : caps123.tagTest 16 := by decide +kernel
theorem tag_123_17 : caps123.tagTest 17 := by decide +kernel
theorem tag_123_18 : caps123.tagTest 18 := by decide +kernel
theorem tag_123_19 : caps123.tagTest 19 := by decide +kernel
theorem tag_123_20 : caps123.tagTest 20 := by decide +kernel
theorem tag_123_21 : caps123.tagTest 21 := by decide +kernel
theorem stay_123_8 : fast123.test 8 := by decide +kernel
theorem stay_123_9 : fast123.test 9 := by decide +kernel
theorem stay_123_10 : fast123.test 10 := by decide +kernel
theorem stay_123_11 : fast123.test 11 := by decide +kernel
theorem stay_123_12 : fast123.test 12 := by decide +kernel
theorem stay_123_13 : fast123.test 13 := by decide +kernel
theorem stay_123_14 : fast123.test 14 := by decide +kernel
theorem stay_123_15 : fast123.test 15 := by decide +kernel
theorem stay_123_16 : fast123.test 16 := by decide +kernel
theorem stay_123_17 : fast123.test 17 := by decide +kernel
theorem stay_123_18 : fast123.test 18 := by decide +kernel
theorem stay_123_19 : fast123.test 19 := by decide +kernel
theorem stay_123_20 : fast123.test 20 := by decide +kernel
theorem stay_123_21 : fast123.test 21 := by decide +kernel

theorem checked123 : Certified caps123 := by
  refine ⟨lines123,idle123,vectors123,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps123.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_123_8,tag_123_9,tag_123_10,tag_123_11,tag_123_12,tag_123_13,tag_123_14,
      tag_123_15,tag_123_16,tag_123_17,tag_123_18,tag_123_19,tag_123_20,tag_123_21,by simp⟩
  · apply checkStay table123
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast123.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_123_8,stay_123_9,stay_123_10,stay_123_11,stay_123_12,stay_123_13,stay_123_14,
      stay_123_15,stay_123_16,stay_123_17,stay_123_18,stay_123_19,stay_123_20,stay_123_21,by simp⟩

#print axioms checked123
end Erdos151.Cap21.Limit.StepFour
