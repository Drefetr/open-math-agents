import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle13 : plan13.idleLine := by decide +kernel
theorem lines13 : caps13.side := by decide +kernel
theorem vectors13 : plan13.vectors := by decide +kernel
theorem table13 : fast13.checked := by decide +kernel

theorem tag_13_8 : caps13.tagTest 8 := by decide +kernel
theorem tag_13_9 : caps13.tagTest 9 := by decide +kernel
theorem tag_13_10 : caps13.tagTest 10 := by decide +kernel
theorem tag_13_11 : caps13.tagTest 11 := by decide +kernel
theorem tag_13_12 : caps13.tagTest 12 := by decide +kernel
theorem tag_13_13 : caps13.tagTest 13 := by decide +kernel
theorem tag_13_14 : caps13.tagTest 14 := by decide +kernel
theorem tag_13_15 : caps13.tagTest 15 := by decide +kernel
theorem tag_13_16 : caps13.tagTest 16 := by decide +kernel
theorem tag_13_17 : caps13.tagTest 17 := by decide +kernel
theorem tag_13_18 : caps13.tagTest 18 := by decide +kernel
theorem tag_13_19 : caps13.tagTest 19 := by decide +kernel
theorem tag_13_20 : caps13.tagTest 20 := by decide +kernel
theorem tag_13_21 : caps13.tagTest 21 := by decide +kernel
theorem stay_13_8 : fast13.test 8 := by decide +kernel
theorem stay_13_9 : fast13.test 9 := by decide +kernel
theorem stay_13_10 : fast13.test 10 := by decide +kernel
theorem stay_13_11 : fast13.test 11 := by decide +kernel
theorem stay_13_12 : fast13.test 12 := by decide +kernel
theorem stay_13_13 : fast13.test 13 := by decide +kernel
theorem stay_13_14 : fast13.test 14 := by decide +kernel
theorem stay_13_15 : fast13.test 15 := by decide +kernel
theorem stay_13_16 : fast13.test 16 := by decide +kernel
theorem stay_13_17 : fast13.test 17 := by decide +kernel
theorem stay_13_18 : fast13.test 18 := by decide +kernel
theorem stay_13_19 : fast13.test 19 := by decide +kernel
theorem stay_13_20 : fast13.test 20 := by decide +kernel
theorem stay_13_21 : fast13.test 21 := by decide +kernel

theorem checked13 : Certified caps13 := by
  refine ⟨lines13,idle13,vectors13,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps13.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_13_8,tag_13_9,tag_13_10,tag_13_11,tag_13_12,tag_13_13,tag_13_14,
      tag_13_15,tag_13_16,tag_13_17,tag_13_18,tag_13_19,tag_13_20,tag_13_21,by simp⟩
  · apply checkStay table13
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast13.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_13_8,stay_13_9,stay_13_10,stay_13_11,stay_13_12,stay_13_13,stay_13_14,
      stay_13_15,stay_13_16,stay_13_17,stay_13_18,stay_13_19,stay_13_20,stay_13_21,by simp⟩

#print axioms checked13
end Erdos151.Cap21.Limit.StepThree
