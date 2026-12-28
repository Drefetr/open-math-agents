import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle117 : plan117.idleLine := by decide +kernel
theorem lines117 : caps117.side := by decide +kernel
theorem vectors117 : plan117.vectors := by decide +kernel
theorem table117 : fast117.checked := by decide +kernel

theorem tag_117_8 : caps117.tagTest 8 := by decide +kernel
theorem tag_117_9 : caps117.tagTest 9 := by decide +kernel
theorem tag_117_10 : caps117.tagTest 10 := by decide +kernel
theorem tag_117_11 : caps117.tagTest 11 := by decide +kernel
theorem tag_117_12 : caps117.tagTest 12 := by decide +kernel
theorem tag_117_13 : caps117.tagTest 13 := by decide +kernel
theorem tag_117_14 : caps117.tagTest 14 := by decide +kernel
theorem tag_117_15 : caps117.tagTest 15 := by decide +kernel
theorem tag_117_16 : caps117.tagTest 16 := by decide +kernel
theorem tag_117_17 : caps117.tagTest 17 := by decide +kernel
theorem tag_117_18 : caps117.tagTest 18 := by decide +kernel
theorem tag_117_19 : caps117.tagTest 19 := by decide +kernel
theorem tag_117_20 : caps117.tagTest 20 := by decide +kernel
theorem tag_117_21 : caps117.tagTest 21 := by decide +kernel
theorem stay_117_8 : fast117.test 8 := by decide +kernel
theorem stay_117_9 : fast117.test 9 := by decide +kernel
theorem stay_117_10 : fast117.test 10 := by decide +kernel
theorem stay_117_11 : fast117.test 11 := by decide +kernel
theorem stay_117_12 : fast117.test 12 := by decide +kernel
theorem stay_117_13 : fast117.test 13 := by decide +kernel
theorem stay_117_14 : fast117.test 14 := by decide +kernel
theorem stay_117_15 : fast117.test 15 := by decide +kernel
theorem stay_117_16 : fast117.test 16 := by decide +kernel
theorem stay_117_17 : fast117.test 17 := by decide +kernel
theorem stay_117_18 : fast117.test 18 := by decide +kernel
theorem stay_117_19 : fast117.test 19 := by decide +kernel
theorem stay_117_20 : fast117.test 20 := by decide +kernel
theorem stay_117_21 : fast117.test 21 := by decide +kernel

theorem checked117 : Certified caps117 := by
  refine ⟨lines117,idle117,vectors117,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps117.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_117_8,tag_117_9,tag_117_10,tag_117_11,tag_117_12,tag_117_13,tag_117_14,
      tag_117_15,tag_117_16,tag_117_17,tag_117_18,tag_117_19,tag_117_20,tag_117_21,by simp⟩
  · apply checkStay table117
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast117.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_117_8,stay_117_9,stay_117_10,stay_117_11,stay_117_12,stay_117_13,stay_117_14,
      stay_117_15,stay_117_16,stay_117_17,stay_117_18,stay_117_19,stay_117_20,stay_117_21,by simp⟩

#print axioms checked117
end Erdos151.Cap21.Limit.StepFour
