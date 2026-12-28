import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle66 : plan66.idleLine := by decide +kernel
theorem lines66 : caps66.side := by decide +kernel
theorem vectors66 : plan66.vectors := by decide +kernel
theorem table66 : fast66.checked := by decide +kernel

theorem tag_66_8 : caps66.tagTest 8 := by decide +kernel
theorem tag_66_9 : caps66.tagTest 9 := by decide +kernel
theorem tag_66_10 : caps66.tagTest 10 := by decide +kernel
theorem tag_66_11 : caps66.tagTest 11 := by decide +kernel
theorem tag_66_12 : caps66.tagTest 12 := by decide +kernel
theorem tag_66_13 : caps66.tagTest 13 := by decide +kernel
theorem tag_66_14 : caps66.tagTest 14 := by decide +kernel
theorem tag_66_15 : caps66.tagTest 15 := by decide +kernel
theorem tag_66_16 : caps66.tagTest 16 := by decide +kernel
theorem tag_66_17 : caps66.tagTest 17 := by decide +kernel
theorem tag_66_18 : caps66.tagTest 18 := by decide +kernel
theorem tag_66_19 : caps66.tagTest 19 := by decide +kernel
theorem tag_66_20 : caps66.tagTest 20 := by decide +kernel
theorem tag_66_21 : caps66.tagTest 21 := by decide +kernel
theorem stay_66_8 : fast66.test 8 := by decide +kernel
theorem stay_66_9 : fast66.test 9 := by decide +kernel
theorem stay_66_10 : fast66.test 10 := by decide +kernel
theorem stay_66_11 : fast66.test 11 := by decide +kernel
theorem stay_66_12 : fast66.test 12 := by decide +kernel
theorem stay_66_13 : fast66.test 13 := by decide +kernel
theorem stay_66_14 : fast66.test 14 := by decide +kernel
theorem stay_66_15 : fast66.test 15 := by decide +kernel
theorem stay_66_16 : fast66.test 16 := by decide +kernel
theorem stay_66_17 : fast66.test 17 := by decide +kernel
theorem stay_66_18 : fast66.test 18 := by decide +kernel
theorem stay_66_19 : fast66.test 19 := by decide +kernel
theorem stay_66_20 : fast66.test 20 := by decide +kernel
theorem stay_66_21 : fast66.test 21 := by decide +kernel

theorem checked66 : Certified caps66 := by
  refine ⟨lines66,idle66,vectors66,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps66.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_66_8,tag_66_9,tag_66_10,tag_66_11,tag_66_12,tag_66_13,tag_66_14,
      tag_66_15,tag_66_16,tag_66_17,tag_66_18,tag_66_19,tag_66_20,tag_66_21,by simp⟩
  · apply checkStay table66
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast66.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_66_8,stay_66_9,stay_66_10,stay_66_11,stay_66_12,stay_66_13,stay_66_14,
      stay_66_15,stay_66_16,stay_66_17,stay_66_18,stay_66_19,stay_66_20,stay_66_21,by simp⟩

#print axioms checked66
end Erdos151.Cap21.Limit.StepFour
