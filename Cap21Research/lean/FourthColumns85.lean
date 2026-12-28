import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle85 : plan85.idleLine := by decide +kernel
theorem lines85 : caps85.side := by decide +kernel
theorem vectors85 : plan85.vectors := by decide +kernel
theorem table85 : fast85.checked := by decide +kernel

theorem tag_85_8 : caps85.tagTest 8 := by decide +kernel
theorem tag_85_9 : caps85.tagTest 9 := by decide +kernel
theorem tag_85_10 : caps85.tagTest 10 := by decide +kernel
theorem tag_85_11 : caps85.tagTest 11 := by decide +kernel
theorem tag_85_12 : caps85.tagTest 12 := by decide +kernel
theorem tag_85_13 : caps85.tagTest 13 := by decide +kernel
theorem tag_85_14 : caps85.tagTest 14 := by decide +kernel
theorem tag_85_15 : caps85.tagTest 15 := by decide +kernel
theorem tag_85_16 : caps85.tagTest 16 := by decide +kernel
theorem tag_85_17 : caps85.tagTest 17 := by decide +kernel
theorem tag_85_18 : caps85.tagTest 18 := by decide +kernel
theorem tag_85_19 : caps85.tagTest 19 := by decide +kernel
theorem tag_85_20 : caps85.tagTest 20 := by decide +kernel
theorem tag_85_21 : caps85.tagTest 21 := by decide +kernel
theorem stay_85_8 : fast85.test 8 := by decide +kernel
theorem stay_85_9 : fast85.test 9 := by decide +kernel
theorem stay_85_10 : fast85.test 10 := by decide +kernel
theorem stay_85_11 : fast85.test 11 := by decide +kernel
theorem stay_85_12 : fast85.test 12 := by decide +kernel
theorem stay_85_13 : fast85.test 13 := by decide +kernel
theorem stay_85_14 : fast85.test 14 := by decide +kernel
theorem stay_85_15 : fast85.test 15 := by decide +kernel
theorem stay_85_16 : fast85.test 16 := by decide +kernel
theorem stay_85_17 : fast85.test 17 := by decide +kernel
theorem stay_85_18 : fast85.test 18 := by decide +kernel
theorem stay_85_19 : fast85.test 19 := by decide +kernel
theorem stay_85_20 : fast85.test 20 := by decide +kernel
theorem stay_85_21 : fast85.test 21 := by decide +kernel

theorem checked85 : Certified caps85 := by
  refine ⟨lines85,idle85,vectors85,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps85.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_85_8,tag_85_9,tag_85_10,tag_85_11,tag_85_12,tag_85_13,tag_85_14,
      tag_85_15,tag_85_16,tag_85_17,tag_85_18,tag_85_19,tag_85_20,tag_85_21,by simp⟩
  · apply checkStay table85
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast85.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_85_8,stay_85_9,stay_85_10,stay_85_11,stay_85_12,stay_85_13,stay_85_14,
      stay_85_15,stay_85_16,stay_85_17,stay_85_18,stay_85_19,stay_85_20,stay_85_21,by simp⟩

#print axioms checked85
end Erdos151.Cap21.Limit.StepFour
