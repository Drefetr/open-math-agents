import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle132 : plan132.idleLine := by decide +kernel
theorem lines132 : caps132.side := by decide +kernel
theorem vectors132 : plan132.vectors := by decide +kernel
theorem table132 : fast132.checked := by decide +kernel

theorem tag_132_8 : caps132.tagTest 8 := by decide +kernel
theorem tag_132_9 : caps132.tagTest 9 := by decide +kernel
theorem tag_132_10 : caps132.tagTest 10 := by decide +kernel
theorem tag_132_11 : caps132.tagTest 11 := by decide +kernel
theorem tag_132_12 : caps132.tagTest 12 := by decide +kernel
theorem tag_132_13 : caps132.tagTest 13 := by decide +kernel
theorem tag_132_14 : caps132.tagTest 14 := by decide +kernel
theorem tag_132_15 : caps132.tagTest 15 := by decide +kernel
theorem tag_132_16 : caps132.tagTest 16 := by decide +kernel
theorem tag_132_17 : caps132.tagTest 17 := by decide +kernel
theorem tag_132_18 : caps132.tagTest 18 := by decide +kernel
theorem tag_132_19 : caps132.tagTest 19 := by decide +kernel
theorem tag_132_20 : caps132.tagTest 20 := by decide +kernel
theorem tag_132_21 : caps132.tagTest 21 := by decide +kernel
theorem stay_132_8 : fast132.test 8 := by decide +kernel
theorem stay_132_9 : fast132.test 9 := by decide +kernel
theorem stay_132_10 : fast132.test 10 := by decide +kernel
theorem stay_132_11 : fast132.test 11 := by decide +kernel
theorem stay_132_12 : fast132.test 12 := by decide +kernel
theorem stay_132_13 : fast132.test 13 := by decide +kernel
theorem stay_132_14 : fast132.test 14 := by decide +kernel
theorem stay_132_15 : fast132.test 15 := by decide +kernel
theorem stay_132_16 : fast132.test 16 := by decide +kernel
theorem stay_132_17 : fast132.test 17 := by decide +kernel
theorem stay_132_18 : fast132.test 18 := by decide +kernel
theorem stay_132_19 : fast132.test 19 := by decide +kernel
theorem stay_132_20 : fast132.test 20 := by decide +kernel
theorem stay_132_21 : fast132.test 21 := by decide +kernel

theorem checked132 : Certified caps132 := by
  refine ⟨lines132,idle132,vectors132,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps132.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_132_8,tag_132_9,tag_132_10,tag_132_11,tag_132_12,tag_132_13,tag_132_14,
      tag_132_15,tag_132_16,tag_132_17,tag_132_18,tag_132_19,tag_132_20,tag_132_21,by simp⟩
  · apply checkStay table132
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast132.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_132_8,stay_132_9,stay_132_10,stay_132_11,stay_132_12,stay_132_13,stay_132_14,
      stay_132_15,stay_132_16,stay_132_17,stay_132_18,stay_132_19,stay_132_20,stay_132_21,by simp⟩

#print axioms checked132
end Erdos151.Cap21.Limit.StepFour
