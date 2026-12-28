import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle125 : plan125.idleLine := by decide +kernel
theorem lines125 : caps125.side := by decide +kernel
theorem vectors125 : plan125.vectors := by decide +kernel
theorem table125 : fast125.checked := by decide +kernel

theorem tag_125_8 : caps125.tagTest 8 := by decide +kernel
theorem tag_125_9 : caps125.tagTest 9 := by decide +kernel
theorem tag_125_10 : caps125.tagTest 10 := by decide +kernel
theorem tag_125_11 : caps125.tagTest 11 := by decide +kernel
theorem tag_125_12 : caps125.tagTest 12 := by decide +kernel
theorem tag_125_13 : caps125.tagTest 13 := by decide +kernel
theorem tag_125_14 : caps125.tagTest 14 := by decide +kernel
theorem tag_125_15 : caps125.tagTest 15 := by decide +kernel
theorem tag_125_16 : caps125.tagTest 16 := by decide +kernel
theorem tag_125_17 : caps125.tagTest 17 := by decide +kernel
theorem tag_125_18 : caps125.tagTest 18 := by decide +kernel
theorem tag_125_19 : caps125.tagTest 19 := by decide +kernel
theorem tag_125_20 : caps125.tagTest 20 := by decide +kernel
theorem tag_125_21 : caps125.tagTest 21 := by decide +kernel
theorem stay_125_8 : fast125.test 8 := by decide +kernel
theorem stay_125_9 : fast125.test 9 := by decide +kernel
theorem stay_125_10 : fast125.test 10 := by decide +kernel
theorem stay_125_11 : fast125.test 11 := by decide +kernel
theorem stay_125_12 : fast125.test 12 := by decide +kernel
theorem stay_125_13 : fast125.test 13 := by decide +kernel
theorem stay_125_14 : fast125.test 14 := by decide +kernel
theorem stay_125_15 : fast125.test 15 := by decide +kernel
theorem stay_125_16 : fast125.test 16 := by decide +kernel
theorem stay_125_17 : fast125.test 17 := by decide +kernel
theorem stay_125_18 : fast125.test 18 := by decide +kernel
theorem stay_125_19 : fast125.test 19 := by decide +kernel
theorem stay_125_20 : fast125.test 20 := by decide +kernel
theorem stay_125_21 : fast125.test 21 := by decide +kernel

theorem checked125 : Certified caps125 := by
  refine ⟨lines125,idle125,vectors125,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps125.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_125_8,tag_125_9,tag_125_10,tag_125_11,tag_125_12,tag_125_13,tag_125_14,
      tag_125_15,tag_125_16,tag_125_17,tag_125_18,tag_125_19,tag_125_20,tag_125_21,by simp⟩
  · apply checkStay table125
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast125.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_125_8,stay_125_9,stay_125_10,stay_125_11,stay_125_12,stay_125_13,stay_125_14,
      stay_125_15,stay_125_16,stay_125_17,stay_125_18,stay_125_19,stay_125_20,stay_125_21,by simp⟩

#print axioms checked125
end Erdos151.Cap21.Limit.StepFour
