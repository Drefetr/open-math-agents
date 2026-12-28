import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle101 : plan101.idleLine := by decide +kernel
theorem lines101 : caps101.side := by decide +kernel
theorem vectors101 : plan101.vectors := by decide +kernel
theorem table101 : fast101.checked := by decide +kernel

theorem tag_101_8 : caps101.tagTest 8 := by decide +kernel
theorem tag_101_9 : caps101.tagTest 9 := by decide +kernel
theorem tag_101_10 : caps101.tagTest 10 := by decide +kernel
theorem tag_101_11 : caps101.tagTest 11 := by decide +kernel
theorem tag_101_12 : caps101.tagTest 12 := by decide +kernel
theorem tag_101_13 : caps101.tagTest 13 := by decide +kernel
theorem tag_101_14 : caps101.tagTest 14 := by decide +kernel
theorem tag_101_15 : caps101.tagTest 15 := by decide +kernel
theorem tag_101_16 : caps101.tagTest 16 := by decide +kernel
theorem tag_101_17 : caps101.tagTest 17 := by decide +kernel
theorem tag_101_18 : caps101.tagTest 18 := by decide +kernel
theorem tag_101_19 : caps101.tagTest 19 := by decide +kernel
theorem tag_101_20 : caps101.tagTest 20 := by decide +kernel
theorem tag_101_21 : caps101.tagTest 21 := by decide +kernel
theorem stay_101_8 : fast101.test 8 := by decide +kernel
theorem stay_101_9 : fast101.test 9 := by decide +kernel
theorem stay_101_10 : fast101.test 10 := by decide +kernel
theorem stay_101_11 : fast101.test 11 := by decide +kernel
theorem stay_101_12 : fast101.test 12 := by decide +kernel
theorem stay_101_13 : fast101.test 13 := by decide +kernel
theorem stay_101_14 : fast101.test 14 := by decide +kernel
theorem stay_101_15 : fast101.test 15 := by decide +kernel
theorem stay_101_16 : fast101.test 16 := by decide +kernel
theorem stay_101_17 : fast101.test 17 := by decide +kernel
theorem stay_101_18 : fast101.test 18 := by decide +kernel
theorem stay_101_19 : fast101.test 19 := by decide +kernel
theorem stay_101_20 : fast101.test 20 := by decide +kernel
theorem stay_101_21 : fast101.test 21 := by decide +kernel

theorem checked101 : Certified caps101 := by
  refine ⟨lines101,idle101,vectors101,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps101.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_101_8,tag_101_9,tag_101_10,tag_101_11,tag_101_12,tag_101_13,tag_101_14,
      tag_101_15,tag_101_16,tag_101_17,tag_101_18,tag_101_19,tag_101_20,tag_101_21,by simp⟩
  · apply checkStay table101
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast101.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_101_8,stay_101_9,stay_101_10,stay_101_11,stay_101_12,stay_101_13,stay_101_14,
      stay_101_15,stay_101_16,stay_101_17,stay_101_18,stay_101_19,stay_101_20,stay_101_21,by simp⟩

#print axioms checked101
end Erdos151.Cap21.Limit.StepFour
