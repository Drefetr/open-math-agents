import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle59 : plan59.idleLine := by decide +kernel
theorem lines59 : caps59.side := by decide +kernel
theorem vectors59 : plan59.vectors := by decide +kernel
theorem table59 : fast59.checked := by decide +kernel

theorem tag_59_8 : caps59.tagTest 8 := by decide +kernel
theorem tag_59_9 : caps59.tagTest 9 := by decide +kernel
theorem tag_59_10 : caps59.tagTest 10 := by decide +kernel
theorem tag_59_11 : caps59.tagTest 11 := by decide +kernel
theorem tag_59_12 : caps59.tagTest 12 := by decide +kernel
theorem tag_59_13 : caps59.tagTest 13 := by decide +kernel
theorem tag_59_14 : caps59.tagTest 14 := by decide +kernel
theorem tag_59_15 : caps59.tagTest 15 := by decide +kernel
theorem tag_59_16 : caps59.tagTest 16 := by decide +kernel
theorem tag_59_17 : caps59.tagTest 17 := by decide +kernel
theorem tag_59_18 : caps59.tagTest 18 := by decide +kernel
theorem tag_59_19 : caps59.tagTest 19 := by decide +kernel
theorem tag_59_20 : caps59.tagTest 20 := by decide +kernel
theorem tag_59_21 : caps59.tagTest 21 := by decide +kernel
theorem stay_59_8 : fast59.test 8 := by decide +kernel
theorem stay_59_9 : fast59.test 9 := by decide +kernel
theorem stay_59_10 : fast59.test 10 := by decide +kernel
theorem stay_59_11 : fast59.test 11 := by decide +kernel
theorem stay_59_12 : fast59.test 12 := by decide +kernel
theorem stay_59_13 : fast59.test 13 := by decide +kernel
theorem stay_59_14 : fast59.test 14 := by decide +kernel
theorem stay_59_15 : fast59.test 15 := by decide +kernel
theorem stay_59_16 : fast59.test 16 := by decide +kernel
theorem stay_59_17 : fast59.test 17 := by decide +kernel
theorem stay_59_18 : fast59.test 18 := by decide +kernel
theorem stay_59_19 : fast59.test 19 := by decide +kernel
theorem stay_59_20 : fast59.test 20 := by decide +kernel
theorem stay_59_21 : fast59.test 21 := by decide +kernel

theorem checked59 : Certified caps59 := by
  refine ⟨lines59,idle59,vectors59,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps59.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_59_8,tag_59_9,tag_59_10,tag_59_11,tag_59_12,tag_59_13,tag_59_14,
      tag_59_15,tag_59_16,tag_59_17,tag_59_18,tag_59_19,tag_59_20,tag_59_21,by simp⟩
  · apply checkStay table59
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast59.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_59_8,stay_59_9,stay_59_10,stay_59_11,stay_59_12,stay_59_13,stay_59_14,
      stay_59_15,stay_59_16,stay_59_17,stay_59_18,stay_59_19,stay_59_20,stay_59_21,by simp⟩

#print axioms checked59
end Erdos151.Cap21.Limit.StepThree
