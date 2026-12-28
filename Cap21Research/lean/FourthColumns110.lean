import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle110 : plan110.idleLine := by decide +kernel
theorem lines110 : caps110.side := by decide +kernel
theorem vectors110 : plan110.vectors := by decide +kernel
theorem table110 : fast110.checked := by decide +kernel

theorem tag_110_8 : caps110.tagTest 8 := by decide +kernel
theorem tag_110_9 : caps110.tagTest 9 := by decide +kernel
theorem tag_110_10 : caps110.tagTest 10 := by decide +kernel
theorem tag_110_11 : caps110.tagTest 11 := by decide +kernel
theorem tag_110_12 : caps110.tagTest 12 := by decide +kernel
theorem tag_110_13 : caps110.tagTest 13 := by decide +kernel
theorem tag_110_14 : caps110.tagTest 14 := by decide +kernel
theorem tag_110_15 : caps110.tagTest 15 := by decide +kernel
theorem tag_110_16 : caps110.tagTest 16 := by decide +kernel
theorem tag_110_17 : caps110.tagTest 17 := by decide +kernel
theorem tag_110_18 : caps110.tagTest 18 := by decide +kernel
theorem tag_110_19 : caps110.tagTest 19 := by decide +kernel
theorem tag_110_20 : caps110.tagTest 20 := by decide +kernel
theorem tag_110_21 : caps110.tagTest 21 := by decide +kernel
theorem stay_110_8 : fast110.test 8 := by decide +kernel
theorem stay_110_9 : fast110.test 9 := by decide +kernel
theorem stay_110_10 : fast110.test 10 := by decide +kernel
theorem stay_110_11 : fast110.test 11 := by decide +kernel
theorem stay_110_12 : fast110.test 12 := by decide +kernel
theorem stay_110_13 : fast110.test 13 := by decide +kernel
theorem stay_110_14 : fast110.test 14 := by decide +kernel
theorem stay_110_15 : fast110.test 15 := by decide +kernel
theorem stay_110_16 : fast110.test 16 := by decide +kernel
theorem stay_110_17 : fast110.test 17 := by decide +kernel
theorem stay_110_18 : fast110.test 18 := by decide +kernel
theorem stay_110_19 : fast110.test 19 := by decide +kernel
theorem stay_110_20 : fast110.test 20 := by decide +kernel
theorem stay_110_21 : fast110.test 21 := by decide +kernel

theorem checked110 : Certified caps110 := by
  refine ⟨lines110,idle110,vectors110,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps110.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_110_8,tag_110_9,tag_110_10,tag_110_11,tag_110_12,tag_110_13,tag_110_14,
      tag_110_15,tag_110_16,tag_110_17,tag_110_18,tag_110_19,tag_110_20,tag_110_21,by simp⟩
  · apply checkStay table110
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast110.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_110_8,stay_110_9,stay_110_10,stay_110_11,stay_110_12,stay_110_13,stay_110_14,
      stay_110_15,stay_110_16,stay_110_17,stay_110_18,stay_110_19,stay_110_20,stay_110_21,by simp⟩

#print axioms checked110
end Erdos151.Cap21.Limit.StepFour
