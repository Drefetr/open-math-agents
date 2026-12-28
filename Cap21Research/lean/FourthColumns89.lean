import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle89 : plan89.idleLine := by decide +kernel
theorem lines89 : caps89.side := by decide +kernel
theorem vectors89 : plan89.vectors := by decide +kernel
theorem table89 : fast89.checked := by decide +kernel

theorem tag_89_8 : caps89.tagTest 8 := by decide +kernel
theorem tag_89_9 : caps89.tagTest 9 := by decide +kernel
theorem tag_89_10 : caps89.tagTest 10 := by decide +kernel
theorem tag_89_11 : caps89.tagTest 11 := by decide +kernel
theorem tag_89_12 : caps89.tagTest 12 := by decide +kernel
theorem tag_89_13 : caps89.tagTest 13 := by decide +kernel
theorem tag_89_14 : caps89.tagTest 14 := by decide +kernel
theorem tag_89_15 : caps89.tagTest 15 := by decide +kernel
theorem tag_89_16 : caps89.tagTest 16 := by decide +kernel
theorem tag_89_17 : caps89.tagTest 17 := by decide +kernel
theorem tag_89_18 : caps89.tagTest 18 := by decide +kernel
theorem tag_89_19 : caps89.tagTest 19 := by decide +kernel
theorem tag_89_20 : caps89.tagTest 20 := by decide +kernel
theorem tag_89_21 : caps89.tagTest 21 := by decide +kernel
theorem stay_89_8 : fast89.test 8 := by decide +kernel
theorem stay_89_9 : fast89.test 9 := by decide +kernel
theorem stay_89_10 : fast89.test 10 := by decide +kernel
theorem stay_89_11 : fast89.test 11 := by decide +kernel
theorem stay_89_12 : fast89.test 12 := by decide +kernel
theorem stay_89_13 : fast89.test 13 := by decide +kernel
theorem stay_89_14 : fast89.test 14 := by decide +kernel
theorem stay_89_15 : fast89.test 15 := by decide +kernel
theorem stay_89_16 : fast89.test 16 := by decide +kernel
theorem stay_89_17 : fast89.test 17 := by decide +kernel
theorem stay_89_18 : fast89.test 18 := by decide +kernel
theorem stay_89_19 : fast89.test 19 := by decide +kernel
theorem stay_89_20 : fast89.test 20 := by decide +kernel
theorem stay_89_21 : fast89.test 21 := by decide +kernel

theorem checked89 : Certified caps89 := by
  refine ⟨lines89,idle89,vectors89,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps89.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_89_8,tag_89_9,tag_89_10,tag_89_11,tag_89_12,tag_89_13,tag_89_14,
      tag_89_15,tag_89_16,tag_89_17,tag_89_18,tag_89_19,tag_89_20,tag_89_21,by simp⟩
  · apply checkStay table89
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast89.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_89_8,stay_89_9,stay_89_10,stay_89_11,stay_89_12,stay_89_13,stay_89_14,
      stay_89_15,stay_89_16,stay_89_17,stay_89_18,stay_89_19,stay_89_20,stay_89_21,by simp⟩

#print axioms checked89
end Erdos151.Cap21.Limit.StepFour
