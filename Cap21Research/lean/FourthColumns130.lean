import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle130 : plan130.idleLine := by decide +kernel
theorem lines130 : caps130.side := by decide +kernel
theorem vectors130 : plan130.vectors := by decide +kernel
theorem table130 : fast130.checked := by decide +kernel

theorem tag_130_8 : caps130.tagTest 8 := by decide +kernel
theorem tag_130_9 : caps130.tagTest 9 := by decide +kernel
theorem tag_130_10 : caps130.tagTest 10 := by decide +kernel
theorem tag_130_11 : caps130.tagTest 11 := by decide +kernel
theorem tag_130_12 : caps130.tagTest 12 := by decide +kernel
theorem tag_130_13 : caps130.tagTest 13 := by decide +kernel
theorem tag_130_14 : caps130.tagTest 14 := by decide +kernel
theorem tag_130_15 : caps130.tagTest 15 := by decide +kernel
theorem tag_130_16 : caps130.tagTest 16 := by decide +kernel
theorem tag_130_17 : caps130.tagTest 17 := by decide +kernel
theorem tag_130_18 : caps130.tagTest 18 := by decide +kernel
theorem tag_130_19 : caps130.tagTest 19 := by decide +kernel
theorem tag_130_20 : caps130.tagTest 20 := by decide +kernel
theorem tag_130_21 : caps130.tagTest 21 := by decide +kernel
theorem stay_130_8 : fast130.test 8 := by decide +kernel
theorem stay_130_9 : fast130.test 9 := by decide +kernel
theorem stay_130_10 : fast130.test 10 := by decide +kernel
theorem stay_130_11 : fast130.test 11 := by decide +kernel
theorem stay_130_12 : fast130.test 12 := by decide +kernel
theorem stay_130_13 : fast130.test 13 := by decide +kernel
theorem stay_130_14 : fast130.test 14 := by decide +kernel
theorem stay_130_15 : fast130.test 15 := by decide +kernel
theorem stay_130_16 : fast130.test 16 := by decide +kernel
theorem stay_130_17 : fast130.test 17 := by decide +kernel
theorem stay_130_18 : fast130.test 18 := by decide +kernel
theorem stay_130_19 : fast130.test 19 := by decide +kernel
theorem stay_130_20 : fast130.test 20 := by decide +kernel
theorem stay_130_21 : fast130.test 21 := by decide +kernel

theorem checked130 : Certified caps130 := by
  refine ⟨lines130,idle130,vectors130,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps130.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_130_8,tag_130_9,tag_130_10,tag_130_11,tag_130_12,tag_130_13,tag_130_14,
      tag_130_15,tag_130_16,tag_130_17,tag_130_18,tag_130_19,tag_130_20,tag_130_21,by simp⟩
  · apply checkStay table130
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast130.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_130_8,stay_130_9,stay_130_10,stay_130_11,stay_130_12,stay_130_13,stay_130_14,
      stay_130_15,stay_130_16,stay_130_17,stay_130_18,stay_130_19,stay_130_20,stay_130_21,by simp⟩

#print axioms checked130
end Erdos151.Cap21.Limit.StepFour
