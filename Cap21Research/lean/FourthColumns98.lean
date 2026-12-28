import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle98 : plan98.idleLine := by decide +kernel
theorem lines98 : caps98.side := by decide +kernel
theorem vectors98 : plan98.vectors := by decide +kernel
theorem table98 : fast98.checked := by decide +kernel

theorem tag_98_8 : caps98.tagTest 8 := by decide +kernel
theorem tag_98_9 : caps98.tagTest 9 := by decide +kernel
theorem tag_98_10 : caps98.tagTest 10 := by decide +kernel
theorem tag_98_11 : caps98.tagTest 11 := by decide +kernel
theorem tag_98_12 : caps98.tagTest 12 := by decide +kernel
theorem tag_98_13 : caps98.tagTest 13 := by decide +kernel
theorem tag_98_14 : caps98.tagTest 14 := by decide +kernel
theorem tag_98_15 : caps98.tagTest 15 := by decide +kernel
theorem tag_98_16 : caps98.tagTest 16 := by decide +kernel
theorem tag_98_17 : caps98.tagTest 17 := by decide +kernel
theorem tag_98_18 : caps98.tagTest 18 := by decide +kernel
theorem tag_98_19 : caps98.tagTest 19 := by decide +kernel
theorem tag_98_20 : caps98.tagTest 20 := by decide +kernel
theorem tag_98_21 : caps98.tagTest 21 := by decide +kernel
theorem stay_98_8 : fast98.test 8 := by decide +kernel
theorem stay_98_9 : fast98.test 9 := by decide +kernel
theorem stay_98_10 : fast98.test 10 := by decide +kernel
theorem stay_98_11 : fast98.test 11 := by decide +kernel
theorem stay_98_12 : fast98.test 12 := by decide +kernel
theorem stay_98_13 : fast98.test 13 := by decide +kernel
theorem stay_98_14 : fast98.test 14 := by decide +kernel
theorem stay_98_15 : fast98.test 15 := by decide +kernel
theorem stay_98_16 : fast98.test 16 := by decide +kernel
theorem stay_98_17 : fast98.test 17 := by decide +kernel
theorem stay_98_18 : fast98.test 18 := by decide +kernel
theorem stay_98_19 : fast98.test 19 := by decide +kernel
theorem stay_98_20 : fast98.test 20 := by decide +kernel
theorem stay_98_21 : fast98.test 21 := by decide +kernel

theorem checked98 : Certified caps98 := by
  refine ⟨lines98,idle98,vectors98,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps98.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_98_8,tag_98_9,tag_98_10,tag_98_11,tag_98_12,tag_98_13,tag_98_14,
      tag_98_15,tag_98_16,tag_98_17,tag_98_18,tag_98_19,tag_98_20,tag_98_21,by simp⟩
  · apply checkStay table98
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast98.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_98_8,stay_98_9,stay_98_10,stay_98_11,stay_98_12,stay_98_13,stay_98_14,
      stay_98_15,stay_98_16,stay_98_17,stay_98_18,stay_98_19,stay_98_20,stay_98_21,by simp⟩

#print axioms checked98
end Erdos151.Cap21.Limit.StepFour
