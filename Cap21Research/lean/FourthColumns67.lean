import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle67 : plan67.idleLine := by decide +kernel
theorem lines67 : caps67.side := by decide +kernel
theorem vectors67 : plan67.vectors := by decide +kernel
theorem table67 : fast67.checked := by decide +kernel

theorem tag_67_8 : caps67.tagTest 8 := by decide +kernel
theorem tag_67_9 : caps67.tagTest 9 := by decide +kernel
theorem tag_67_10 : caps67.tagTest 10 := by decide +kernel
theorem tag_67_11 : caps67.tagTest 11 := by decide +kernel
theorem tag_67_12 : caps67.tagTest 12 := by decide +kernel
theorem tag_67_13 : caps67.tagTest 13 := by decide +kernel
theorem tag_67_14 : caps67.tagTest 14 := by decide +kernel
theorem tag_67_15 : caps67.tagTest 15 := by decide +kernel
theorem tag_67_16 : caps67.tagTest 16 := by decide +kernel
theorem tag_67_17 : caps67.tagTest 17 := by decide +kernel
theorem tag_67_18 : caps67.tagTest 18 := by decide +kernel
theorem tag_67_19 : caps67.tagTest 19 := by decide +kernel
theorem tag_67_20 : caps67.tagTest 20 := by decide +kernel
theorem tag_67_21 : caps67.tagTest 21 := by decide +kernel
theorem stay_67_8 : fast67.test 8 := by decide +kernel
theorem stay_67_9 : fast67.test 9 := by decide +kernel
theorem stay_67_10 : fast67.test 10 := by decide +kernel
theorem stay_67_11 : fast67.test 11 := by decide +kernel
theorem stay_67_12 : fast67.test 12 := by decide +kernel
theorem stay_67_13 : fast67.test 13 := by decide +kernel
theorem stay_67_14 : fast67.test 14 := by decide +kernel
theorem stay_67_15 : fast67.test 15 := by decide +kernel
theorem stay_67_16 : fast67.test 16 := by decide +kernel
theorem stay_67_17 : fast67.test 17 := by decide +kernel
theorem stay_67_18 : fast67.test 18 := by decide +kernel
theorem stay_67_19 : fast67.test 19 := by decide +kernel
theorem stay_67_20 : fast67.test 20 := by decide +kernel
theorem stay_67_21 : fast67.test 21 := by decide +kernel

theorem checked67 : Certified caps67 := by
  refine ⟨lines67,idle67,vectors67,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps67.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_67_8,tag_67_9,tag_67_10,tag_67_11,tag_67_12,tag_67_13,tag_67_14,
      tag_67_15,tag_67_16,tag_67_17,tag_67_18,tag_67_19,tag_67_20,tag_67_21,by simp⟩
  · apply checkStay table67
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast67.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_67_8,stay_67_9,stay_67_10,stay_67_11,stay_67_12,stay_67_13,stay_67_14,
      stay_67_15,stay_67_16,stay_67_17,stay_67_18,stay_67_19,stay_67_20,stay_67_21,by simp⟩

#print axioms checked67
end Erdos151.Cap21.Limit.StepFour
