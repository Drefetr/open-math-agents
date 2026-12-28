import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle115 : plan115.idleLine := by decide +kernel
theorem lines115 : caps115.side := by decide +kernel
theorem vectors115 : plan115.vectors := by decide +kernel
theorem table115 : fast115.checked := by decide +kernel

theorem tag_115_8 : caps115.tagTest 8 := by decide +kernel
theorem tag_115_9 : caps115.tagTest 9 := by decide +kernel
theorem tag_115_10 : caps115.tagTest 10 := by decide +kernel
theorem tag_115_11 : caps115.tagTest 11 := by decide +kernel
theorem tag_115_12 : caps115.tagTest 12 := by decide +kernel
theorem tag_115_13 : caps115.tagTest 13 := by decide +kernel
theorem tag_115_14 : caps115.tagTest 14 := by decide +kernel
theorem tag_115_15 : caps115.tagTest 15 := by decide +kernel
theorem tag_115_16 : caps115.tagTest 16 := by decide +kernel
theorem tag_115_17 : caps115.tagTest 17 := by decide +kernel
theorem tag_115_18 : caps115.tagTest 18 := by decide +kernel
theorem tag_115_19 : caps115.tagTest 19 := by decide +kernel
theorem tag_115_20 : caps115.tagTest 20 := by decide +kernel
theorem tag_115_21 : caps115.tagTest 21 := by decide +kernel
theorem stay_115_8 : fast115.test 8 := by decide +kernel
theorem stay_115_9 : fast115.test 9 := by decide +kernel
theorem stay_115_10 : fast115.test 10 := by decide +kernel
theorem stay_115_11 : fast115.test 11 := by decide +kernel
theorem stay_115_12 : fast115.test 12 := by decide +kernel
theorem stay_115_13 : fast115.test 13 := by decide +kernel
theorem stay_115_14 : fast115.test 14 := by decide +kernel
theorem stay_115_15 : fast115.test 15 := by decide +kernel
theorem stay_115_16 : fast115.test 16 := by decide +kernel
theorem stay_115_17 : fast115.test 17 := by decide +kernel
theorem stay_115_18 : fast115.test 18 := by decide +kernel
theorem stay_115_19 : fast115.test 19 := by decide +kernel
theorem stay_115_20 : fast115.test 20 := by decide +kernel
theorem stay_115_21 : fast115.test 21 := by decide +kernel

theorem checked115 : Certified caps115 := by
  refine ⟨lines115,idle115,vectors115,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps115.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_115_8,tag_115_9,tag_115_10,tag_115_11,tag_115_12,tag_115_13,tag_115_14,
      tag_115_15,tag_115_16,tag_115_17,tag_115_18,tag_115_19,tag_115_20,tag_115_21,by simp⟩
  · apply checkStay table115
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast115.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_115_8,stay_115_9,stay_115_10,stay_115_11,stay_115_12,stay_115_13,stay_115_14,
      stay_115_15,stay_115_16,stay_115_17,stay_115_18,stay_115_19,stay_115_20,stay_115_21,by simp⟩

#print axioms checked115
end Erdos151.Cap21.Limit.StepFour
