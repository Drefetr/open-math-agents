import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle53 : plan53.idleLine := by decide +kernel
theorem lines53 : caps53.side := by decide +kernel
theorem vectors53 : plan53.vectors := by decide +kernel
theorem table53 : fast53.checked := by decide +kernel

theorem tag_53_8 : caps53.tagTest 8 := by decide +kernel
theorem tag_53_9 : caps53.tagTest 9 := by decide +kernel
theorem tag_53_10 : caps53.tagTest 10 := by decide +kernel
theorem tag_53_11 : caps53.tagTest 11 := by decide +kernel
theorem tag_53_12 : caps53.tagTest 12 := by decide +kernel
theorem tag_53_13 : caps53.tagTest 13 := by decide +kernel
theorem tag_53_14 : caps53.tagTest 14 := by decide +kernel
theorem tag_53_15 : caps53.tagTest 15 := by decide +kernel
theorem tag_53_16 : caps53.tagTest 16 := by decide +kernel
theorem tag_53_17 : caps53.tagTest 17 := by decide +kernel
theorem tag_53_18 : caps53.tagTest 18 := by decide +kernel
theorem tag_53_19 : caps53.tagTest 19 := by decide +kernel
theorem tag_53_20 : caps53.tagTest 20 := by decide +kernel
theorem tag_53_21 : caps53.tagTest 21 := by decide +kernel
theorem stay_53_8 : fast53.test 8 := by decide +kernel
theorem stay_53_9 : fast53.test 9 := by decide +kernel
theorem stay_53_10 : fast53.test 10 := by decide +kernel
theorem stay_53_11 : fast53.test 11 := by decide +kernel
theorem stay_53_12 : fast53.test 12 := by decide +kernel
theorem stay_53_13 : fast53.test 13 := by decide +kernel
theorem stay_53_14 : fast53.test 14 := by decide +kernel
theorem stay_53_15 : fast53.test 15 := by decide +kernel
theorem stay_53_16 : fast53.test 16 := by decide +kernel
theorem stay_53_17 : fast53.test 17 := by decide +kernel
theorem stay_53_18 : fast53.test 18 := by decide +kernel
theorem stay_53_19 : fast53.test 19 := by decide +kernel
theorem stay_53_20 : fast53.test 20 := by decide +kernel
theorem stay_53_21 : fast53.test 21 := by decide +kernel

theorem checked53 : Certified caps53 := by
  refine ⟨lines53,idle53,vectors53,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps53.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_53_8,tag_53_9,tag_53_10,tag_53_11,tag_53_12,tag_53_13,tag_53_14,
      tag_53_15,tag_53_16,tag_53_17,tag_53_18,tag_53_19,tag_53_20,tag_53_21,by simp⟩
  · apply checkStay table53
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast53.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_53_8,stay_53_9,stay_53_10,stay_53_11,stay_53_12,stay_53_13,stay_53_14,
      stay_53_15,stay_53_16,stay_53_17,stay_53_18,stay_53_19,stay_53_20,stay_53_21,by simp⟩

#print axioms checked53
end Erdos151.Cap21.Limit.StepThree
