import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle128 : plan128.idleLine := by decide +kernel
theorem lines128 : caps128.side := by decide +kernel
theorem vectors128 : plan128.vectors := by decide +kernel
theorem table128 : fast128.checked := by decide +kernel

theorem tag_128_8 : caps128.tagTest 8 := by decide +kernel
theorem tag_128_9 : caps128.tagTest 9 := by decide +kernel
theorem tag_128_10 : caps128.tagTest 10 := by decide +kernel
theorem tag_128_11 : caps128.tagTest 11 := by decide +kernel
theorem tag_128_12 : caps128.tagTest 12 := by decide +kernel
theorem tag_128_13 : caps128.tagTest 13 := by decide +kernel
theorem tag_128_14 : caps128.tagTest 14 := by decide +kernel
theorem tag_128_15 : caps128.tagTest 15 := by decide +kernel
theorem tag_128_16 : caps128.tagTest 16 := by decide +kernel
theorem tag_128_17 : caps128.tagTest 17 := by decide +kernel
theorem tag_128_18 : caps128.tagTest 18 := by decide +kernel
theorem tag_128_19 : caps128.tagTest 19 := by decide +kernel
theorem tag_128_20 : caps128.tagTest 20 := by decide +kernel
theorem tag_128_21 : caps128.tagTest 21 := by decide +kernel
theorem stay_128_8 : fast128.test 8 := by decide +kernel
theorem stay_128_9 : fast128.test 9 := by decide +kernel
theorem stay_128_10 : fast128.test 10 := by decide +kernel
theorem stay_128_11 : fast128.test 11 := by decide +kernel
theorem stay_128_12 : fast128.test 12 := by decide +kernel
theorem stay_128_13 : fast128.test 13 := by decide +kernel
theorem stay_128_14 : fast128.test 14 := by decide +kernel
theorem stay_128_15 : fast128.test 15 := by decide +kernel
theorem stay_128_16 : fast128.test 16 := by decide +kernel
theorem stay_128_17 : fast128.test 17 := by decide +kernel
theorem stay_128_18 : fast128.test 18 := by decide +kernel
theorem stay_128_19 : fast128.test 19 := by decide +kernel
theorem stay_128_20 : fast128.test 20 := by decide +kernel
theorem stay_128_21 : fast128.test 21 := by decide +kernel

theorem checked128 : Certified caps128 := by
  refine ⟨lines128,idle128,vectors128,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps128.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_128_8,tag_128_9,tag_128_10,tag_128_11,tag_128_12,tag_128_13,tag_128_14,
      tag_128_15,tag_128_16,tag_128_17,tag_128_18,tag_128_19,tag_128_20,tag_128_21,by simp⟩
  · apply checkStay table128
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast128.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_128_8,stay_128_9,stay_128_10,stay_128_11,stay_128_12,stay_128_13,stay_128_14,
      stay_128_15,stay_128_16,stay_128_17,stay_128_18,stay_128_19,stay_128_20,stay_128_21,by simp⟩

#print axioms checked128
end Erdos151.Cap21.Limit.StepFour
