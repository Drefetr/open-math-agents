import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle122 : plan122.idleLine := by decide +kernel
theorem lines122 : caps122.side := by decide +kernel
theorem vectors122 : plan122.vectors := by decide +kernel
theorem table122 : fast122.checked := by decide +kernel

theorem tag_122_8 : caps122.tagTest 8 := by decide +kernel
theorem tag_122_9 : caps122.tagTest 9 := by decide +kernel
theorem tag_122_10 : caps122.tagTest 10 := by decide +kernel
theorem tag_122_11 : caps122.tagTest 11 := by decide +kernel
theorem tag_122_12 : caps122.tagTest 12 := by decide +kernel
theorem tag_122_13 : caps122.tagTest 13 := by decide +kernel
theorem tag_122_14 : caps122.tagTest 14 := by decide +kernel
theorem tag_122_15 : caps122.tagTest 15 := by decide +kernel
theorem tag_122_16 : caps122.tagTest 16 := by decide +kernel
theorem tag_122_17 : caps122.tagTest 17 := by decide +kernel
theorem tag_122_18 : caps122.tagTest 18 := by decide +kernel
theorem tag_122_19 : caps122.tagTest 19 := by decide +kernel
theorem tag_122_20 : caps122.tagTest 20 := by decide +kernel
theorem tag_122_21 : caps122.tagTest 21 := by decide +kernel
theorem stay_122_8 : fast122.test 8 := by decide +kernel
theorem stay_122_9 : fast122.test 9 := by decide +kernel
theorem stay_122_10 : fast122.test 10 := by decide +kernel
theorem stay_122_11 : fast122.test 11 := by decide +kernel
theorem stay_122_12 : fast122.test 12 := by decide +kernel
theorem stay_122_13 : fast122.test 13 := by decide +kernel
theorem stay_122_14 : fast122.test 14 := by decide +kernel
theorem stay_122_15 : fast122.test 15 := by decide +kernel
theorem stay_122_16 : fast122.test 16 := by decide +kernel
theorem stay_122_17 : fast122.test 17 := by decide +kernel
theorem stay_122_18 : fast122.test 18 := by decide +kernel
theorem stay_122_19 : fast122.test 19 := by decide +kernel
theorem stay_122_20 : fast122.test 20 := by decide +kernel
theorem stay_122_21 : fast122.test 21 := by decide +kernel

theorem checked122 : Certified caps122 := by
  refine ⟨lines122,idle122,vectors122,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps122.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_122_8,tag_122_9,tag_122_10,tag_122_11,tag_122_12,tag_122_13,tag_122_14,
      tag_122_15,tag_122_16,tag_122_17,tag_122_18,tag_122_19,tag_122_20,tag_122_21,by simp⟩
  · apply checkStay table122
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast122.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_122_8,stay_122_9,stay_122_10,stay_122_11,stay_122_12,stay_122_13,stay_122_14,
      stay_122_15,stay_122_16,stay_122_17,stay_122_18,stay_122_19,stay_122_20,stay_122_21,by simp⟩

#print axioms checked122
end Erdos151.Cap21.Limit.StepFour
