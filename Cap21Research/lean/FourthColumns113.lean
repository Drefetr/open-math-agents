import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle113 : plan113.idleLine := by decide +kernel
theorem lines113 : caps113.side := by decide +kernel
theorem vectors113 : plan113.vectors := by decide +kernel
theorem table113 : fast113.checked := by decide +kernel

theorem tag_113_8 : caps113.tagTest 8 := by decide +kernel
theorem tag_113_9 : caps113.tagTest 9 := by decide +kernel
theorem tag_113_10 : caps113.tagTest 10 := by decide +kernel
theorem tag_113_11 : caps113.tagTest 11 := by decide +kernel
theorem tag_113_12 : caps113.tagTest 12 := by decide +kernel
theorem tag_113_13 : caps113.tagTest 13 := by decide +kernel
theorem tag_113_14 : caps113.tagTest 14 := by decide +kernel
theorem tag_113_15 : caps113.tagTest 15 := by decide +kernel
theorem tag_113_16 : caps113.tagTest 16 := by decide +kernel
theorem tag_113_17 : caps113.tagTest 17 := by decide +kernel
theorem tag_113_18 : caps113.tagTest 18 := by decide +kernel
theorem tag_113_19 : caps113.tagTest 19 := by decide +kernel
theorem tag_113_20 : caps113.tagTest 20 := by decide +kernel
theorem tag_113_21 : caps113.tagTest 21 := by decide +kernel
theorem stay_113_8 : fast113.test 8 := by decide +kernel
theorem stay_113_9 : fast113.test 9 := by decide +kernel
theorem stay_113_10 : fast113.test 10 := by decide +kernel
theorem stay_113_11 : fast113.test 11 := by decide +kernel
theorem stay_113_12 : fast113.test 12 := by decide +kernel
theorem stay_113_13 : fast113.test 13 := by decide +kernel
theorem stay_113_14 : fast113.test 14 := by decide +kernel
theorem stay_113_15 : fast113.test 15 := by decide +kernel
theorem stay_113_16 : fast113.test 16 := by decide +kernel
theorem stay_113_17 : fast113.test 17 := by decide +kernel
theorem stay_113_18 : fast113.test 18 := by decide +kernel
theorem stay_113_19 : fast113.test 19 := by decide +kernel
theorem stay_113_20 : fast113.test 20 := by decide +kernel
theorem stay_113_21 : fast113.test 21 := by decide +kernel

theorem checked113 : Certified caps113 := by
  refine ⟨lines113,idle113,vectors113,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps113.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_113_8,tag_113_9,tag_113_10,tag_113_11,tag_113_12,tag_113_13,tag_113_14,
      tag_113_15,tag_113_16,tag_113_17,tag_113_18,tag_113_19,tag_113_20,tag_113_21,by simp⟩
  · apply checkStay table113
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast113.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_113_8,stay_113_9,stay_113_10,stay_113_11,stay_113_12,stay_113_13,stay_113_14,
      stay_113_15,stay_113_16,stay_113_17,stay_113_18,stay_113_19,stay_113_20,stay_113_21,by simp⟩

#print axioms checked113
end Erdos151.Cap21.Limit.StepFour
