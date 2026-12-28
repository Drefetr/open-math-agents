import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle93 : plan93.idleLine := by decide +kernel
theorem lines93 : caps93.side := by decide +kernel
theorem vectors93 : plan93.vectors := by decide +kernel
theorem table93 : fast93.checked := by decide +kernel

theorem tag_93_8 : caps93.tagTest 8 := by decide +kernel
theorem tag_93_9 : caps93.tagTest 9 := by decide +kernel
theorem tag_93_10 : caps93.tagTest 10 := by decide +kernel
theorem tag_93_11 : caps93.tagTest 11 := by decide +kernel
theorem tag_93_12 : caps93.tagTest 12 := by decide +kernel
theorem tag_93_13 : caps93.tagTest 13 := by decide +kernel
theorem tag_93_14 : caps93.tagTest 14 := by decide +kernel
theorem tag_93_15 : caps93.tagTest 15 := by decide +kernel
theorem tag_93_16 : caps93.tagTest 16 := by decide +kernel
theorem tag_93_17 : caps93.tagTest 17 := by decide +kernel
theorem tag_93_18 : caps93.tagTest 18 := by decide +kernel
theorem tag_93_19 : caps93.tagTest 19 := by decide +kernel
theorem tag_93_20 : caps93.tagTest 20 := by decide +kernel
theorem tag_93_21 : caps93.tagTest 21 := by decide +kernel
theorem stay_93_8 : fast93.test 8 := by decide +kernel
theorem stay_93_9 : fast93.test 9 := by decide +kernel
theorem stay_93_10 : fast93.test 10 := by decide +kernel
theorem stay_93_11 : fast93.test 11 := by decide +kernel
theorem stay_93_12 : fast93.test 12 := by decide +kernel
theorem stay_93_13 : fast93.test 13 := by decide +kernel
theorem stay_93_14 : fast93.test 14 := by decide +kernel
theorem stay_93_15 : fast93.test 15 := by decide +kernel
theorem stay_93_16 : fast93.test 16 := by decide +kernel
theorem stay_93_17 : fast93.test 17 := by decide +kernel
theorem stay_93_18 : fast93.test 18 := by decide +kernel
theorem stay_93_19 : fast93.test 19 := by decide +kernel
theorem stay_93_20 : fast93.test 20 := by decide +kernel
theorem stay_93_21 : fast93.test 21 := by decide +kernel

theorem checked93 : Certified caps93 := by
  refine ⟨lines93,idle93,vectors93,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps93.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_93_8,tag_93_9,tag_93_10,tag_93_11,tag_93_12,tag_93_13,tag_93_14,
      tag_93_15,tag_93_16,tag_93_17,tag_93_18,tag_93_19,tag_93_20,tag_93_21,by simp⟩
  · apply checkStay table93
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast93.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_93_8,stay_93_9,stay_93_10,stay_93_11,stay_93_12,stay_93_13,stay_93_14,
      stay_93_15,stay_93_16,stay_93_17,stay_93_18,stay_93_19,stay_93_20,stay_93_21,by simp⟩

#print axioms checked93
end Erdos151.Cap21.Limit.StepFour
