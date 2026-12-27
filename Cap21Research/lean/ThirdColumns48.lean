import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle48 : plan48.idleLine := by decide +kernel
theorem lines48 : caps48.side := by decide +kernel
theorem vectors48 : plan48.vectors := by decide +kernel
theorem table48 : fast48.checked := by decide +kernel

theorem tag_48_8 : caps48.tagTest 8 := by decide +kernel
theorem tag_48_9 : caps48.tagTest 9 := by decide +kernel
theorem tag_48_10 : caps48.tagTest 10 := by decide +kernel
theorem tag_48_11 : caps48.tagTest 11 := by decide +kernel
theorem tag_48_12 : caps48.tagTest 12 := by decide +kernel
theorem tag_48_13 : caps48.tagTest 13 := by decide +kernel
theorem tag_48_14 : caps48.tagTest 14 := by decide +kernel
theorem tag_48_15 : caps48.tagTest 15 := by decide +kernel
theorem tag_48_16 : caps48.tagTest 16 := by decide +kernel
theorem tag_48_17 : caps48.tagTest 17 := by decide +kernel
theorem tag_48_18 : caps48.tagTest 18 := by decide +kernel
theorem tag_48_19 : caps48.tagTest 19 := by decide +kernel
theorem tag_48_20 : caps48.tagTest 20 := by decide +kernel
theorem tag_48_21 : caps48.tagTest 21 := by decide +kernel
theorem stay_48_8 : fast48.test 8 := by decide +kernel
theorem stay_48_9 : fast48.test 9 := by decide +kernel
theorem stay_48_10 : fast48.test 10 := by decide +kernel
theorem stay_48_11 : fast48.test 11 := by decide +kernel
theorem stay_48_12 : fast48.test 12 := by decide +kernel
theorem stay_48_13 : fast48.test 13 := by decide +kernel
theorem stay_48_14 : fast48.test 14 := by decide +kernel
theorem stay_48_15 : fast48.test 15 := by decide +kernel
theorem stay_48_16 : fast48.test 16 := by decide +kernel
theorem stay_48_17 : fast48.test 17 := by decide +kernel
theorem stay_48_18 : fast48.test 18 := by decide +kernel
theorem stay_48_19 : fast48.test 19 := by decide +kernel
theorem stay_48_20 : fast48.test 20 := by decide +kernel
theorem stay_48_21 : fast48.test 21 := by decide +kernel

theorem checked48 : Certified caps48 := by
  refine ⟨lines48,idle48,vectors48,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps48.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_48_8,tag_48_9,tag_48_10,tag_48_11,tag_48_12,tag_48_13,tag_48_14,
      tag_48_15,tag_48_16,tag_48_17,tag_48_18,tag_48_19,tag_48_20,tag_48_21,by simp⟩
  · apply checkStay table48
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast48.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_48_8,stay_48_9,stay_48_10,stay_48_11,stay_48_12,stay_48_13,stay_48_14,
      stay_48_15,stay_48_16,stay_48_17,stay_48_18,stay_48_19,stay_48_20,stay_48_21,by simp⟩

#print axioms checked48
end Erdos151.Cap21.Limit.StepThree
