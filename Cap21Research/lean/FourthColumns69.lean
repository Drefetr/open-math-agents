import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle69 : plan69.idleLine := by decide +kernel
theorem lines69 : caps69.side := by decide +kernel
theorem vectors69 : plan69.vectors := by decide +kernel
theorem table69 : fast69.checked := by decide +kernel

theorem tag_69_8 : caps69.tagTest 8 := by decide +kernel
theorem tag_69_9 : caps69.tagTest 9 := by decide +kernel
theorem tag_69_10 : caps69.tagTest 10 := by decide +kernel
theorem tag_69_11 : caps69.tagTest 11 := by decide +kernel
theorem tag_69_12 : caps69.tagTest 12 := by decide +kernel
theorem tag_69_13 : caps69.tagTest 13 := by decide +kernel
theorem tag_69_14 : caps69.tagTest 14 := by decide +kernel
theorem tag_69_15 : caps69.tagTest 15 := by decide +kernel
theorem tag_69_16 : caps69.tagTest 16 := by decide +kernel
theorem tag_69_17 : caps69.tagTest 17 := by decide +kernel
theorem tag_69_18 : caps69.tagTest 18 := by decide +kernel
theorem tag_69_19 : caps69.tagTest 19 := by decide +kernel
theorem tag_69_20 : caps69.tagTest 20 := by decide +kernel
theorem tag_69_21 : caps69.tagTest 21 := by decide +kernel
theorem stay_69_8 : fast69.test 8 := by decide +kernel
theorem stay_69_9 : fast69.test 9 := by decide +kernel
theorem stay_69_10 : fast69.test 10 := by decide +kernel
theorem stay_69_11 : fast69.test 11 := by decide +kernel
theorem stay_69_12 : fast69.test 12 := by decide +kernel
theorem stay_69_13 : fast69.test 13 := by decide +kernel
theorem stay_69_14 : fast69.test 14 := by decide +kernel
theorem stay_69_15 : fast69.test 15 := by decide +kernel
theorem stay_69_16 : fast69.test 16 := by decide +kernel
theorem stay_69_17 : fast69.test 17 := by decide +kernel
theorem stay_69_18 : fast69.test 18 := by decide +kernel
theorem stay_69_19 : fast69.test 19 := by decide +kernel
theorem stay_69_20 : fast69.test 20 := by decide +kernel
theorem stay_69_21 : fast69.test 21 := by decide +kernel

theorem checked69 : Certified caps69 := by
  refine ⟨lines69,idle69,vectors69,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps69.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_69_8,tag_69_9,tag_69_10,tag_69_11,tag_69_12,tag_69_13,tag_69_14,
      tag_69_15,tag_69_16,tag_69_17,tag_69_18,tag_69_19,tag_69_20,tag_69_21,by simp⟩
  · apply checkStay table69
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast69.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_69_8,stay_69_9,stay_69_10,stay_69_11,stay_69_12,stay_69_13,stay_69_14,
      stay_69_15,stay_69_16,stay_69_17,stay_69_18,stay_69_19,stay_69_20,stay_69_21,by simp⟩

#print axioms checked69
end Erdos151.Cap21.Limit.StepFour
