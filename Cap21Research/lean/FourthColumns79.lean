import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle79 : plan79.idleLine := by decide +kernel
theorem lines79 : caps79.side := by decide +kernel
theorem vectors79 : plan79.vectors := by decide +kernel
theorem table79 : fast79.checked := by decide +kernel

theorem tag_79_8 : caps79.tagTest 8 := by decide +kernel
theorem tag_79_9 : caps79.tagTest 9 := by decide +kernel
theorem tag_79_10 : caps79.tagTest 10 := by decide +kernel
theorem tag_79_11 : caps79.tagTest 11 := by decide +kernel
theorem tag_79_12 : caps79.tagTest 12 := by decide +kernel
theorem tag_79_13 : caps79.tagTest 13 := by decide +kernel
theorem tag_79_14 : caps79.tagTest 14 := by decide +kernel
theorem tag_79_15 : caps79.tagTest 15 := by decide +kernel
theorem tag_79_16 : caps79.tagTest 16 := by decide +kernel
theorem tag_79_17 : caps79.tagTest 17 := by decide +kernel
theorem tag_79_18 : caps79.tagTest 18 := by decide +kernel
theorem tag_79_19 : caps79.tagTest 19 := by decide +kernel
theorem tag_79_20 : caps79.tagTest 20 := by decide +kernel
theorem tag_79_21 : caps79.tagTest 21 := by decide +kernel
theorem stay_79_8 : fast79.test 8 := by decide +kernel
theorem stay_79_9 : fast79.test 9 := by decide +kernel
theorem stay_79_10 : fast79.test 10 := by decide +kernel
theorem stay_79_11 : fast79.test 11 := by decide +kernel
theorem stay_79_12 : fast79.test 12 := by decide +kernel
theorem stay_79_13 : fast79.test 13 := by decide +kernel
theorem stay_79_14 : fast79.test 14 := by decide +kernel
theorem stay_79_15 : fast79.test 15 := by decide +kernel
theorem stay_79_16 : fast79.test 16 := by decide +kernel
theorem stay_79_17 : fast79.test 17 := by decide +kernel
theorem stay_79_18 : fast79.test 18 := by decide +kernel
theorem stay_79_19 : fast79.test 19 := by decide +kernel
theorem stay_79_20 : fast79.test 20 := by decide +kernel
theorem stay_79_21 : fast79.test 21 := by decide +kernel

theorem checked79 : Certified caps79 := by
  refine ⟨lines79,idle79,vectors79,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps79.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_79_8,tag_79_9,tag_79_10,tag_79_11,tag_79_12,tag_79_13,tag_79_14,
      tag_79_15,tag_79_16,tag_79_17,tag_79_18,tag_79_19,tag_79_20,tag_79_21,by simp⟩
  · apply checkStay table79
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast79.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_79_8,stay_79_9,stay_79_10,stay_79_11,stay_79_12,stay_79_13,stay_79_14,
      stay_79_15,stay_79_16,stay_79_17,stay_79_18,stay_79_19,stay_79_20,stay_79_21,by simp⟩

#print axioms checked79
end Erdos151.Cap21.Limit.StepFour
