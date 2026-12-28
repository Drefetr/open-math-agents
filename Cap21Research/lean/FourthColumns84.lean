import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle84 : plan84.idleLine := by decide +kernel
theorem lines84 : caps84.side := by decide +kernel
theorem vectors84 : plan84.vectors := by decide +kernel
theorem table84 : fast84.checked := by decide +kernel

theorem tag_84_8 : caps84.tagTest 8 := by decide +kernel
theorem tag_84_9 : caps84.tagTest 9 := by decide +kernel
theorem tag_84_10 : caps84.tagTest 10 := by decide +kernel
theorem tag_84_11 : caps84.tagTest 11 := by decide +kernel
theorem tag_84_12 : caps84.tagTest 12 := by decide +kernel
theorem tag_84_13 : caps84.tagTest 13 := by decide +kernel
theorem tag_84_14 : caps84.tagTest 14 := by decide +kernel
theorem tag_84_15 : caps84.tagTest 15 := by decide +kernel
theorem tag_84_16 : caps84.tagTest 16 := by decide +kernel
theorem tag_84_17 : caps84.tagTest 17 := by decide +kernel
theorem tag_84_18 : caps84.tagTest 18 := by decide +kernel
theorem tag_84_19 : caps84.tagTest 19 := by decide +kernel
theorem tag_84_20 : caps84.tagTest 20 := by decide +kernel
theorem tag_84_21 : caps84.tagTest 21 := by decide +kernel
theorem stay_84_8 : fast84.test 8 := by decide +kernel
theorem stay_84_9 : fast84.test 9 := by decide +kernel
theorem stay_84_10 : fast84.test 10 := by decide +kernel
theorem stay_84_11 : fast84.test 11 := by decide +kernel
theorem stay_84_12 : fast84.test 12 := by decide +kernel
theorem stay_84_13 : fast84.test 13 := by decide +kernel
theorem stay_84_14 : fast84.test 14 := by decide +kernel
theorem stay_84_15 : fast84.test 15 := by decide +kernel
theorem stay_84_16 : fast84.test 16 := by decide +kernel
theorem stay_84_17 : fast84.test 17 := by decide +kernel
theorem stay_84_18 : fast84.test 18 := by decide +kernel
theorem stay_84_19 : fast84.test 19 := by decide +kernel
theorem stay_84_20 : fast84.test 20 := by decide +kernel
theorem stay_84_21 : fast84.test 21 := by decide +kernel

theorem checked84 : Certified caps84 := by
  refine ⟨lines84,idle84,vectors84,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps84.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_84_8,tag_84_9,tag_84_10,tag_84_11,tag_84_12,tag_84_13,tag_84_14,
      tag_84_15,tag_84_16,tag_84_17,tag_84_18,tag_84_19,tag_84_20,tag_84_21,by simp⟩
  · apply checkStay table84
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast84.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_84_8,stay_84_9,stay_84_10,stay_84_11,stay_84_12,stay_84_13,stay_84_14,
      stay_84_15,stay_84_16,stay_84_17,stay_84_18,stay_84_19,stay_84_20,stay_84_21,by simp⟩

#print axioms checked84
end Erdos151.Cap21.Limit.StepFour
