import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle90 : plan90.idleLine := by decide +kernel
theorem lines90 : caps90.side := by decide +kernel
theorem vectors90 : plan90.vectors := by decide +kernel
theorem table90 : fast90.checked := by decide +kernel

theorem tag_90_8 : caps90.tagTest 8 := by decide +kernel
theorem tag_90_9 : caps90.tagTest 9 := by decide +kernel
theorem tag_90_10 : caps90.tagTest 10 := by decide +kernel
theorem tag_90_11 : caps90.tagTest 11 := by decide +kernel
theorem tag_90_12 : caps90.tagTest 12 := by decide +kernel
theorem tag_90_13 : caps90.tagTest 13 := by decide +kernel
theorem tag_90_14 : caps90.tagTest 14 := by decide +kernel
theorem tag_90_15 : caps90.tagTest 15 := by decide +kernel
theorem tag_90_16 : caps90.tagTest 16 := by decide +kernel
theorem tag_90_17 : caps90.tagTest 17 := by decide +kernel
theorem tag_90_18 : caps90.tagTest 18 := by decide +kernel
theorem tag_90_19 : caps90.tagTest 19 := by decide +kernel
theorem tag_90_20 : caps90.tagTest 20 := by decide +kernel
theorem tag_90_21 : caps90.tagTest 21 := by decide +kernel
theorem stay_90_8 : fast90.test 8 := by decide +kernel
theorem stay_90_9 : fast90.test 9 := by decide +kernel
theorem stay_90_10 : fast90.test 10 := by decide +kernel
theorem stay_90_11 : fast90.test 11 := by decide +kernel
theorem stay_90_12 : fast90.test 12 := by decide +kernel
theorem stay_90_13 : fast90.test 13 := by decide +kernel
theorem stay_90_14 : fast90.test 14 := by decide +kernel
theorem stay_90_15 : fast90.test 15 := by decide +kernel
theorem stay_90_16 : fast90.test 16 := by decide +kernel
theorem stay_90_17 : fast90.test 17 := by decide +kernel
theorem stay_90_18 : fast90.test 18 := by decide +kernel
theorem stay_90_19 : fast90.test 19 := by decide +kernel
theorem stay_90_20 : fast90.test 20 := by decide +kernel
theorem stay_90_21 : fast90.test 21 := by decide +kernel

theorem checked90 : Certified caps90 := by
  refine ⟨lines90,idle90,vectors90,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps90.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_90_8,tag_90_9,tag_90_10,tag_90_11,tag_90_12,tag_90_13,tag_90_14,
      tag_90_15,tag_90_16,tag_90_17,tag_90_18,tag_90_19,tag_90_20,tag_90_21,by simp⟩
  · apply checkStay table90
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast90.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_90_8,stay_90_9,stay_90_10,stay_90_11,stay_90_12,stay_90_13,stay_90_14,
      stay_90_15,stay_90_16,stay_90_17,stay_90_18,stay_90_19,stay_90_20,stay_90_21,by simp⟩

#print axioms checked90
end Erdos151.Cap21.Limit.StepFour
