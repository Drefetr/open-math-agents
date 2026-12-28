import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle114 : plan114.idleLine := by decide +kernel
theorem lines114 : caps114.side := by decide +kernel
theorem vectors114 : plan114.vectors := by decide +kernel
theorem table114 : fast114.checked := by decide +kernel

theorem tag_114_8 : caps114.tagTest 8 := by decide +kernel
theorem tag_114_9 : caps114.tagTest 9 := by decide +kernel
theorem tag_114_10 : caps114.tagTest 10 := by decide +kernel
theorem tag_114_11 : caps114.tagTest 11 := by decide +kernel
theorem tag_114_12 : caps114.tagTest 12 := by decide +kernel
theorem tag_114_13 : caps114.tagTest 13 := by decide +kernel
theorem tag_114_14 : caps114.tagTest 14 := by decide +kernel
theorem tag_114_15 : caps114.tagTest 15 := by decide +kernel
theorem tag_114_16 : caps114.tagTest 16 := by decide +kernel
theorem tag_114_17 : caps114.tagTest 17 := by decide +kernel
theorem tag_114_18 : caps114.tagTest 18 := by decide +kernel
theorem tag_114_19 : caps114.tagTest 19 := by decide +kernel
theorem tag_114_20 : caps114.tagTest 20 := by decide +kernel
theorem tag_114_21 : caps114.tagTest 21 := by decide +kernel
theorem stay_114_8 : fast114.test 8 := by decide +kernel
theorem stay_114_9 : fast114.test 9 := by decide +kernel
theorem stay_114_10 : fast114.test 10 := by decide +kernel
theorem stay_114_11 : fast114.test 11 := by decide +kernel
theorem stay_114_12 : fast114.test 12 := by decide +kernel
theorem stay_114_13 : fast114.test 13 := by decide +kernel
theorem stay_114_14 : fast114.test 14 := by decide +kernel
theorem stay_114_15 : fast114.test 15 := by decide +kernel
theorem stay_114_16 : fast114.test 16 := by decide +kernel
theorem stay_114_17 : fast114.test 17 := by decide +kernel
theorem stay_114_18 : fast114.test 18 := by decide +kernel
theorem stay_114_19 : fast114.test 19 := by decide +kernel
theorem stay_114_20 : fast114.test 20 := by decide +kernel
theorem stay_114_21 : fast114.test 21 := by decide +kernel

theorem checked114 : Certified caps114 := by
  refine ⟨lines114,idle114,vectors114,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps114.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_114_8,tag_114_9,tag_114_10,tag_114_11,tag_114_12,tag_114_13,tag_114_14,
      tag_114_15,tag_114_16,tag_114_17,tag_114_18,tag_114_19,tag_114_20,tag_114_21,by simp⟩
  · apply checkStay table114
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast114.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_114_8,stay_114_9,stay_114_10,stay_114_11,stay_114_12,stay_114_13,stay_114_14,
      stay_114_15,stay_114_16,stay_114_17,stay_114_18,stay_114_19,stay_114_20,stay_114_21,by simp⟩

#print axioms checked114
end Erdos151.Cap21.Limit.StepFour
