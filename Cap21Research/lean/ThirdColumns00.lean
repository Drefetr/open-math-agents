import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle0 : plan0.idleLine := by decide +kernel
theorem lines0 : caps0.side := by decide +kernel
theorem vectors0 : plan0.vectors := by decide +kernel
theorem table0 : fast0.checked := by decide +kernel

theorem tag_0_8 : caps0.tagTest 8 := by decide +kernel
theorem tag_0_9 : caps0.tagTest 9 := by decide +kernel
theorem tag_0_10 : caps0.tagTest 10 := by decide +kernel
theorem tag_0_11 : caps0.tagTest 11 := by decide +kernel
theorem tag_0_12 : caps0.tagTest 12 := by decide +kernel
theorem tag_0_13 : caps0.tagTest 13 := by decide +kernel
theorem tag_0_14 : caps0.tagTest 14 := by decide +kernel
theorem tag_0_15 : caps0.tagTest 15 := by decide +kernel
theorem tag_0_16 : caps0.tagTest 16 := by decide +kernel
theorem tag_0_17 : caps0.tagTest 17 := by decide +kernel
theorem tag_0_18 : caps0.tagTest 18 := by decide +kernel
theorem tag_0_19 : caps0.tagTest 19 := by decide +kernel
theorem tag_0_20 : caps0.tagTest 20 := by decide +kernel
theorem tag_0_21 : caps0.tagTest 21 := by decide +kernel
theorem stay_0_8 : fast0.test 8 := by decide +kernel
theorem stay_0_9 : fast0.test 9 := by decide +kernel
theorem stay_0_10 : fast0.test 10 := by decide +kernel
theorem stay_0_11 : fast0.test 11 := by decide +kernel
theorem stay_0_12 : fast0.test 12 := by decide +kernel
theorem stay_0_13 : fast0.test 13 := by decide +kernel
theorem stay_0_14 : fast0.test 14 := by decide +kernel
theorem stay_0_15 : fast0.test 15 := by decide +kernel
theorem stay_0_16 : fast0.test 16 := by decide +kernel
theorem stay_0_17 : fast0.test 17 := by decide +kernel
theorem stay_0_18 : fast0.test 18 := by decide +kernel
theorem stay_0_19 : fast0.test 19 := by decide +kernel
theorem stay_0_20 : fast0.test 20 := by decide +kernel
theorem stay_0_21 : fast0.test 21 := by decide +kernel

theorem checked0 : Certified caps0 := by
  refine ⟨lines0,idle0,vectors0,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps0.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_0_8,tag_0_9,tag_0_10,tag_0_11,tag_0_12,tag_0_13,tag_0_14,
      tag_0_15,tag_0_16,tag_0_17,tag_0_18,tag_0_19,tag_0_20,tag_0_21,by simp⟩
  · apply checkStay table0
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast0.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_0_8,stay_0_9,stay_0_10,stay_0_11,stay_0_12,stay_0_13,stay_0_14,
      stay_0_15,stay_0_16,stay_0_17,stay_0_18,stay_0_19,stay_0_20,stay_0_21,by simp⟩

#print axioms checked0
end Erdos151.Cap21.Limit.StepThree
