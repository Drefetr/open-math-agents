import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle116 : plan116.idleLine := by decide +kernel
theorem lines116 : caps116.side := by decide +kernel
theorem vectors116 : plan116.vectors := by decide +kernel
theorem table116 : fast116.checked := by decide +kernel

theorem tag_116_8 : caps116.tagTest 8 := by decide +kernel
theorem tag_116_9 : caps116.tagTest 9 := by decide +kernel
theorem tag_116_10 : caps116.tagTest 10 := by decide +kernel
theorem tag_116_11 : caps116.tagTest 11 := by decide +kernel
theorem tag_116_12 : caps116.tagTest 12 := by decide +kernel
theorem tag_116_13 : caps116.tagTest 13 := by decide +kernel
theorem tag_116_14 : caps116.tagTest 14 := by decide +kernel
theorem tag_116_15 : caps116.tagTest 15 := by decide +kernel
theorem tag_116_16 : caps116.tagTest 16 := by decide +kernel
theorem tag_116_17 : caps116.tagTest 17 := by decide +kernel
theorem tag_116_18 : caps116.tagTest 18 := by decide +kernel
theorem tag_116_19 : caps116.tagTest 19 := by decide +kernel
theorem tag_116_20 : caps116.tagTest 20 := by decide +kernel
theorem tag_116_21 : caps116.tagTest 21 := by decide +kernel
theorem stay_116_8 : fast116.test 8 := by decide +kernel
theorem stay_116_9 : fast116.test 9 := by decide +kernel
theorem stay_116_10 : fast116.test 10 := by decide +kernel
theorem stay_116_11 : fast116.test 11 := by decide +kernel
theorem stay_116_12 : fast116.test 12 := by decide +kernel
theorem stay_116_13 : fast116.test 13 := by decide +kernel
theorem stay_116_14 : fast116.test 14 := by decide +kernel
theorem stay_116_15 : fast116.test 15 := by decide +kernel
theorem stay_116_16 : fast116.test 16 := by decide +kernel
theorem stay_116_17 : fast116.test 17 := by decide +kernel
theorem stay_116_18 : fast116.test 18 := by decide +kernel
theorem stay_116_19 : fast116.test 19 := by decide +kernel
theorem stay_116_20 : fast116.test 20 := by decide +kernel
theorem stay_116_21 : fast116.test 21 := by decide +kernel

theorem checked116 : Certified caps116 := by
  refine ⟨lines116,idle116,vectors116,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps116.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_116_8,tag_116_9,tag_116_10,tag_116_11,tag_116_12,tag_116_13,tag_116_14,
      tag_116_15,tag_116_16,tag_116_17,tag_116_18,tag_116_19,tag_116_20,tag_116_21,by simp⟩
  · apply checkStay table116
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast116.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_116_8,stay_116_9,stay_116_10,stay_116_11,stay_116_12,stay_116_13,stay_116_14,
      stay_116_15,stay_116_16,stay_116_17,stay_116_18,stay_116_19,stay_116_20,stay_116_21,by simp⟩

#print axioms checked116
end Erdos151.Cap21.Limit.StepFour
