import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle75 : plan75.idleLine := by decide +kernel
theorem lines75 : caps75.side := by decide +kernel
theorem vectors75 : plan75.vectors := by decide +kernel
theorem table75 : fast75.checked := by decide +kernel

theorem tag_75_8 : caps75.tagTest 8 := by decide +kernel
theorem tag_75_9 : caps75.tagTest 9 := by decide +kernel
theorem tag_75_10 : caps75.tagTest 10 := by decide +kernel
theorem tag_75_11 : caps75.tagTest 11 := by decide +kernel
theorem tag_75_12 : caps75.tagTest 12 := by decide +kernel
theorem tag_75_13 : caps75.tagTest 13 := by decide +kernel
theorem tag_75_14 : caps75.tagTest 14 := by decide +kernel
theorem tag_75_15 : caps75.tagTest 15 := by decide +kernel
theorem tag_75_16 : caps75.tagTest 16 := by decide +kernel
theorem tag_75_17 : caps75.tagTest 17 := by decide +kernel
theorem tag_75_18 : caps75.tagTest 18 := by decide +kernel
theorem tag_75_19 : caps75.tagTest 19 := by decide +kernel
theorem tag_75_20 : caps75.tagTest 20 := by decide +kernel
theorem tag_75_21 : caps75.tagTest 21 := by decide +kernel
theorem stay_75_8 : fast75.test 8 := by decide +kernel
theorem stay_75_9 : fast75.test 9 := by decide +kernel
theorem stay_75_10 : fast75.test 10 := by decide +kernel
theorem stay_75_11 : fast75.test 11 := by decide +kernel
theorem stay_75_12 : fast75.test 12 := by decide +kernel
theorem stay_75_13 : fast75.test 13 := by decide +kernel
theorem stay_75_14 : fast75.test 14 := by decide +kernel
theorem stay_75_15 : fast75.test 15 := by decide +kernel
theorem stay_75_16 : fast75.test 16 := by decide +kernel
theorem stay_75_17 : fast75.test 17 := by decide +kernel
theorem stay_75_18 : fast75.test 18 := by decide +kernel
theorem stay_75_19 : fast75.test 19 := by decide +kernel
theorem stay_75_20 : fast75.test 20 := by decide +kernel
theorem stay_75_21 : fast75.test 21 := by decide +kernel

theorem checked75 : Certified caps75 := by
  refine ⟨lines75,idle75,vectors75,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps75.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_75_8,tag_75_9,tag_75_10,tag_75_11,tag_75_12,tag_75_13,tag_75_14,
      tag_75_15,tag_75_16,tag_75_17,tag_75_18,tag_75_19,tag_75_20,tag_75_21,by simp⟩
  · apply checkStay table75
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast75.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_75_8,stay_75_9,stay_75_10,stay_75_11,stay_75_12,stay_75_13,stay_75_14,
      stay_75_15,stay_75_16,stay_75_17,stay_75_18,stay_75_19,stay_75_20,stay_75_21,by simp⟩

#print axioms checked75
end Erdos151.Cap21.Limit.StepFour
