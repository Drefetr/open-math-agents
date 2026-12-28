import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle80 : plan80.idleLine := by decide +kernel
theorem lines80 : caps80.side := by decide +kernel
theorem vectors80 : plan80.vectors := by decide +kernel
theorem table80 : fast80.checked := by decide +kernel

theorem tag_80_8 : caps80.tagTest 8 := by decide +kernel
theorem tag_80_9 : caps80.tagTest 9 := by decide +kernel
theorem tag_80_10 : caps80.tagTest 10 := by decide +kernel
theorem tag_80_11 : caps80.tagTest 11 := by decide +kernel
theorem tag_80_12 : caps80.tagTest 12 := by decide +kernel
theorem tag_80_13 : caps80.tagTest 13 := by decide +kernel
theorem tag_80_14 : caps80.tagTest 14 := by decide +kernel
theorem tag_80_15 : caps80.tagTest 15 := by decide +kernel
theorem tag_80_16 : caps80.tagTest 16 := by decide +kernel
theorem tag_80_17 : caps80.tagTest 17 := by decide +kernel
theorem tag_80_18 : caps80.tagTest 18 := by decide +kernel
theorem tag_80_19 : caps80.tagTest 19 := by decide +kernel
theorem tag_80_20 : caps80.tagTest 20 := by decide +kernel
theorem tag_80_21 : caps80.tagTest 21 := by decide +kernel
theorem stay_80_8 : fast80.test 8 := by decide +kernel
theorem stay_80_9 : fast80.test 9 := by decide +kernel
theorem stay_80_10 : fast80.test 10 := by decide +kernel
theorem stay_80_11 : fast80.test 11 := by decide +kernel
theorem stay_80_12 : fast80.test 12 := by decide +kernel
theorem stay_80_13 : fast80.test 13 := by decide +kernel
theorem stay_80_14 : fast80.test 14 := by decide +kernel
theorem stay_80_15 : fast80.test 15 := by decide +kernel
theorem stay_80_16 : fast80.test 16 := by decide +kernel
theorem stay_80_17 : fast80.test 17 := by decide +kernel
theorem stay_80_18 : fast80.test 18 := by decide +kernel
theorem stay_80_19 : fast80.test 19 := by decide +kernel
theorem stay_80_20 : fast80.test 20 := by decide +kernel
theorem stay_80_21 : fast80.test 21 := by decide +kernel

theorem checked80 : Certified caps80 := by
  refine ⟨lines80,idle80,vectors80,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps80.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_80_8,tag_80_9,tag_80_10,tag_80_11,tag_80_12,tag_80_13,tag_80_14,
      tag_80_15,tag_80_16,tag_80_17,tag_80_18,tag_80_19,tag_80_20,tag_80_21,by simp⟩
  · apply checkStay table80
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast80.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_80_8,stay_80_9,stay_80_10,stay_80_11,stay_80_12,stay_80_13,stay_80_14,
      stay_80_15,stay_80_16,stay_80_17,stay_80_18,stay_80_19,stay_80_20,stay_80_21,by simp⟩

#print axioms checked80
end Erdos151.Cap21.Limit.StepFour
