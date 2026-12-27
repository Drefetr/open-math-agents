import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle29 : plan29.idleLine := by decide +kernel
theorem lines29 : caps29.side := by decide +kernel
theorem vectors29 : plan29.vectors := by decide +kernel
theorem table29 : fast29.checked := by decide +kernel

theorem tag_29_8 : caps29.tagTest 8 := by decide +kernel
theorem tag_29_9 : caps29.tagTest 9 := by decide +kernel
theorem tag_29_10 : caps29.tagTest 10 := by decide +kernel
theorem tag_29_11 : caps29.tagTest 11 := by decide +kernel
theorem tag_29_12 : caps29.tagTest 12 := by decide +kernel
theorem tag_29_13 : caps29.tagTest 13 := by decide +kernel
theorem tag_29_14 : caps29.tagTest 14 := by decide +kernel
theorem tag_29_15 : caps29.tagTest 15 := by decide +kernel
theorem tag_29_16 : caps29.tagTest 16 := by decide +kernel
theorem tag_29_17 : caps29.tagTest 17 := by decide +kernel
theorem tag_29_18 : caps29.tagTest 18 := by decide +kernel
theorem tag_29_19 : caps29.tagTest 19 := by decide +kernel
theorem tag_29_20 : caps29.tagTest 20 := by decide +kernel
theorem tag_29_21 : caps29.tagTest 21 := by decide +kernel
theorem stay_29_8 : fast29.test 8 := by decide +kernel
theorem stay_29_9 : fast29.test 9 := by decide +kernel
theorem stay_29_10 : fast29.test 10 := by decide +kernel
theorem stay_29_11 : fast29.test 11 := by decide +kernel
theorem stay_29_12 : fast29.test 12 := by decide +kernel
theorem stay_29_13 : fast29.test 13 := by decide +kernel
theorem stay_29_14 : fast29.test 14 := by decide +kernel
theorem stay_29_15 : fast29.test 15 := by decide +kernel
theorem stay_29_16 : fast29.test 16 := by decide +kernel
theorem stay_29_17 : fast29.test 17 := by decide +kernel
theorem stay_29_18 : fast29.test 18 := by decide +kernel
theorem stay_29_19 : fast29.test 19 := by decide +kernel
theorem stay_29_20 : fast29.test 20 := by decide +kernel
theorem stay_29_21 : fast29.test 21 := by decide +kernel

theorem checked29 : Certified caps29 := by
  refine ⟨lines29,idle29,vectors29,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps29.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_29_8,tag_29_9,tag_29_10,tag_29_11,tag_29_12,tag_29_13,tag_29_14,
      tag_29_15,tag_29_16,tag_29_17,tag_29_18,tag_29_19,tag_29_20,tag_29_21,by simp⟩
  · apply checkStay table29
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast29.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_29_8,stay_29_9,stay_29_10,stay_29_11,stay_29_12,stay_29_13,stay_29_14,
      stay_29_15,stay_29_16,stay_29_17,stay_29_18,stay_29_19,stay_29_20,stay_29_21,by simp⟩

#print axioms checked29
end Erdos151.Cap21.Limit.StepThree
