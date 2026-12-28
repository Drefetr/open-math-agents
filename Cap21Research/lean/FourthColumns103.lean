import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle103 : plan103.idleLine := by decide +kernel
theorem lines103 : caps103.side := by decide +kernel
theorem vectors103 : plan103.vectors := by decide +kernel
theorem table103 : fast103.checked := by decide +kernel

theorem tag_103_8 : caps103.tagTest 8 := by decide +kernel
theorem tag_103_9 : caps103.tagTest 9 := by decide +kernel
theorem tag_103_10 : caps103.tagTest 10 := by decide +kernel
theorem tag_103_11 : caps103.tagTest 11 := by decide +kernel
theorem tag_103_12 : caps103.tagTest 12 := by decide +kernel
theorem tag_103_13 : caps103.tagTest 13 := by decide +kernel
theorem tag_103_14 : caps103.tagTest 14 := by decide +kernel
theorem tag_103_15 : caps103.tagTest 15 := by decide +kernel
theorem tag_103_16 : caps103.tagTest 16 := by decide +kernel
theorem tag_103_17 : caps103.tagTest 17 := by decide +kernel
theorem tag_103_18 : caps103.tagTest 18 := by decide +kernel
theorem tag_103_19 : caps103.tagTest 19 := by decide +kernel
theorem tag_103_20 : caps103.tagTest 20 := by decide +kernel
theorem tag_103_21 : caps103.tagTest 21 := by decide +kernel
theorem stay_103_8 : fast103.test 8 := by decide +kernel
theorem stay_103_9 : fast103.test 9 := by decide +kernel
theorem stay_103_10 : fast103.test 10 := by decide +kernel
theorem stay_103_11 : fast103.test 11 := by decide +kernel
theorem stay_103_12 : fast103.test 12 := by decide +kernel
theorem stay_103_13 : fast103.test 13 := by decide +kernel
theorem stay_103_14 : fast103.test 14 := by decide +kernel
theorem stay_103_15 : fast103.test 15 := by decide +kernel
theorem stay_103_16 : fast103.test 16 := by decide +kernel
theorem stay_103_17 : fast103.test 17 := by decide +kernel
theorem stay_103_18 : fast103.test 18 := by decide +kernel
theorem stay_103_19 : fast103.test 19 := by decide +kernel
theorem stay_103_20 : fast103.test 20 := by decide +kernel
theorem stay_103_21 : fast103.test 21 := by decide +kernel

theorem checked103 : Certified caps103 := by
  refine ⟨lines103,idle103,vectors103,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps103.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_103_8,tag_103_9,tag_103_10,tag_103_11,tag_103_12,tag_103_13,tag_103_14,
      tag_103_15,tag_103_16,tag_103_17,tag_103_18,tag_103_19,tag_103_20,tag_103_21,by simp⟩
  · apply checkStay table103
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast103.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_103_8,stay_103_9,stay_103_10,stay_103_11,stay_103_12,stay_103_13,stay_103_14,
      stay_103_15,stay_103_16,stay_103_17,stay_103_18,stay_103_19,stay_103_20,stay_103_21,by simp⟩

#print axioms checked103
end Erdos151.Cap21.Limit.StepFour
