import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle120 : plan120.idleLine := by decide +kernel
theorem lines120 : caps120.side := by decide +kernel
theorem vectors120 : plan120.vectors := by decide +kernel
theorem table120 : fast120.checked := by decide +kernel

theorem tag_120_8 : caps120.tagTest 8 := by decide +kernel
theorem tag_120_9 : caps120.tagTest 9 := by decide +kernel
theorem tag_120_10 : caps120.tagTest 10 := by decide +kernel
theorem tag_120_11 : caps120.tagTest 11 := by decide +kernel
theorem tag_120_12 : caps120.tagTest 12 := by decide +kernel
theorem tag_120_13 : caps120.tagTest 13 := by decide +kernel
theorem tag_120_14 : caps120.tagTest 14 := by decide +kernel
theorem tag_120_15 : caps120.tagTest 15 := by decide +kernel
theorem tag_120_16 : caps120.tagTest 16 := by decide +kernel
theorem tag_120_17 : caps120.tagTest 17 := by decide +kernel
theorem tag_120_18 : caps120.tagTest 18 := by decide +kernel
theorem tag_120_19 : caps120.tagTest 19 := by decide +kernel
theorem tag_120_20 : caps120.tagTest 20 := by decide +kernel
theorem tag_120_21 : caps120.tagTest 21 := by decide +kernel
theorem stay_120_8 : fast120.test 8 := by decide +kernel
theorem stay_120_9 : fast120.test 9 := by decide +kernel
theorem stay_120_10 : fast120.test 10 := by decide +kernel
theorem stay_120_11 : fast120.test 11 := by decide +kernel
theorem stay_120_12 : fast120.test 12 := by decide +kernel
theorem stay_120_13 : fast120.test 13 := by decide +kernel
theorem stay_120_14 : fast120.test 14 := by decide +kernel
theorem stay_120_15 : fast120.test 15 := by decide +kernel
theorem stay_120_16 : fast120.test 16 := by decide +kernel
theorem stay_120_17 : fast120.test 17 := by decide +kernel
theorem stay_120_18 : fast120.test 18 := by decide +kernel
theorem stay_120_19 : fast120.test 19 := by decide +kernel
theorem stay_120_20 : fast120.test 20 := by decide +kernel
theorem stay_120_21 : fast120.test 21 := by decide +kernel

theorem checked120 : Certified caps120 := by
  refine ⟨lines120,idle120,vectors120,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps120.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_120_8,tag_120_9,tag_120_10,tag_120_11,tag_120_12,tag_120_13,tag_120_14,
      tag_120_15,tag_120_16,tag_120_17,tag_120_18,tag_120_19,tag_120_20,tag_120_21,by simp⟩
  · apply checkStay table120
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast120.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_120_8,stay_120_9,stay_120_10,stay_120_11,stay_120_12,stay_120_13,stay_120_14,
      stay_120_15,stay_120_16,stay_120_17,stay_120_18,stay_120_19,stay_120_20,stay_120_21,by simp⟩

#print axioms checked120
end Erdos151.Cap21.Limit.StepFour
