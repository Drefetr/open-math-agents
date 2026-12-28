import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle121 : plan121.idleLine := by decide +kernel
theorem lines121 : caps121.side := by decide +kernel
theorem vectors121 : plan121.vectors := by decide +kernel
theorem table121 : fast121.checked := by decide +kernel

theorem tag_121_8 : caps121.tagTest 8 := by decide +kernel
theorem tag_121_9 : caps121.tagTest 9 := by decide +kernel
theorem tag_121_10 : caps121.tagTest 10 := by decide +kernel
theorem tag_121_11 : caps121.tagTest 11 := by decide +kernel
theorem tag_121_12 : caps121.tagTest 12 := by decide +kernel
theorem tag_121_13 : caps121.tagTest 13 := by decide +kernel
theorem tag_121_14 : caps121.tagTest 14 := by decide +kernel
theorem tag_121_15 : caps121.tagTest 15 := by decide +kernel
theorem tag_121_16 : caps121.tagTest 16 := by decide +kernel
theorem tag_121_17 : caps121.tagTest 17 := by decide +kernel
theorem tag_121_18 : caps121.tagTest 18 := by decide +kernel
theorem tag_121_19 : caps121.tagTest 19 := by decide +kernel
theorem tag_121_20 : caps121.tagTest 20 := by decide +kernel
theorem tag_121_21 : caps121.tagTest 21 := by decide +kernel
theorem stay_121_8 : fast121.test 8 := by decide +kernel
theorem stay_121_9 : fast121.test 9 := by decide +kernel
theorem stay_121_10 : fast121.test 10 := by decide +kernel
theorem stay_121_11 : fast121.test 11 := by decide +kernel
theorem stay_121_12 : fast121.test 12 := by decide +kernel
theorem stay_121_13 : fast121.test 13 := by decide +kernel
theorem stay_121_14 : fast121.test 14 := by decide +kernel
theorem stay_121_15 : fast121.test 15 := by decide +kernel
theorem stay_121_16 : fast121.test 16 := by decide +kernel
theorem stay_121_17 : fast121.test 17 := by decide +kernel
theorem stay_121_18 : fast121.test 18 := by decide +kernel
theorem stay_121_19 : fast121.test 19 := by decide +kernel
theorem stay_121_20 : fast121.test 20 := by decide +kernel
theorem stay_121_21 : fast121.test 21 := by decide +kernel

theorem checked121 : Certified caps121 := by
  refine ⟨lines121,idle121,vectors121,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps121.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_121_8,tag_121_9,tag_121_10,tag_121_11,tag_121_12,tag_121_13,tag_121_14,
      tag_121_15,tag_121_16,tag_121_17,tag_121_18,tag_121_19,tag_121_20,tag_121_21,by simp⟩
  · apply checkStay table121
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast121.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_121_8,stay_121_9,stay_121_10,stay_121_11,stay_121_12,stay_121_13,stay_121_14,
      stay_121_15,stay_121_16,stay_121_17,stay_121_18,stay_121_19,stay_121_20,stay_121_21,by simp⟩

#print axioms checked121
end Erdos151.Cap21.Limit.StepFour
