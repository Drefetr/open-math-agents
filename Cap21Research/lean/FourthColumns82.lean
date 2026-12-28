import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle82 : plan82.idleLine := by decide +kernel
theorem lines82 : caps82.side := by decide +kernel
theorem vectors82 : plan82.vectors := by decide +kernel
theorem table82 : fast82.checked := by decide +kernel

theorem tag_82_8 : caps82.tagTest 8 := by decide +kernel
theorem tag_82_9 : caps82.tagTest 9 := by decide +kernel
theorem tag_82_10 : caps82.tagTest 10 := by decide +kernel
theorem tag_82_11 : caps82.tagTest 11 := by decide +kernel
theorem tag_82_12 : caps82.tagTest 12 := by decide +kernel
theorem tag_82_13 : caps82.tagTest 13 := by decide +kernel
theorem tag_82_14 : caps82.tagTest 14 := by decide +kernel
theorem tag_82_15 : caps82.tagTest 15 := by decide +kernel
theorem tag_82_16 : caps82.tagTest 16 := by decide +kernel
theorem tag_82_17 : caps82.tagTest 17 := by decide +kernel
theorem tag_82_18 : caps82.tagTest 18 := by decide +kernel
theorem tag_82_19 : caps82.tagTest 19 := by decide +kernel
theorem tag_82_20 : caps82.tagTest 20 := by decide +kernel
theorem tag_82_21 : caps82.tagTest 21 := by decide +kernel
theorem stay_82_8 : fast82.test 8 := by decide +kernel
theorem stay_82_9 : fast82.test 9 := by decide +kernel
theorem stay_82_10 : fast82.test 10 := by decide +kernel
theorem stay_82_11 : fast82.test 11 := by decide +kernel
theorem stay_82_12 : fast82.test 12 := by decide +kernel
theorem stay_82_13 : fast82.test 13 := by decide +kernel
theorem stay_82_14 : fast82.test 14 := by decide +kernel
theorem stay_82_15 : fast82.test 15 := by decide +kernel
theorem stay_82_16 : fast82.test 16 := by decide +kernel
theorem stay_82_17 : fast82.test 17 := by decide +kernel
theorem stay_82_18 : fast82.test 18 := by decide +kernel
theorem stay_82_19 : fast82.test 19 := by decide +kernel
theorem stay_82_20 : fast82.test 20 := by decide +kernel
theorem stay_82_21 : fast82.test 21 := by decide +kernel

theorem checked82 : Certified caps82 := by
  refine ⟨lines82,idle82,vectors82,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps82.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_82_8,tag_82_9,tag_82_10,tag_82_11,tag_82_12,tag_82_13,tag_82_14,
      tag_82_15,tag_82_16,tag_82_17,tag_82_18,tag_82_19,tag_82_20,tag_82_21,by simp⟩
  · apply checkStay table82
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast82.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_82_8,stay_82_9,stay_82_10,stay_82_11,stay_82_12,stay_82_13,stay_82_14,
      stay_82_15,stay_82_16,stay_82_17,stay_82_18,stay_82_19,stay_82_20,stay_82_21,by simp⟩

#print axioms checked82
end Erdos151.Cap21.Limit.StepFour
