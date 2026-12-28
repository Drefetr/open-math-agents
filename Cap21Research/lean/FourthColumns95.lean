import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle95 : plan95.idleLine := by decide +kernel
theorem lines95 : caps95.side := by decide +kernel
theorem vectors95 : plan95.vectors := by decide +kernel
theorem table95 : fast95.checked := by decide +kernel

theorem tag_95_8 : caps95.tagTest 8 := by decide +kernel
theorem tag_95_9 : caps95.tagTest 9 := by decide +kernel
theorem tag_95_10 : caps95.tagTest 10 := by decide +kernel
theorem tag_95_11 : caps95.tagTest 11 := by decide +kernel
theorem tag_95_12 : caps95.tagTest 12 := by decide +kernel
theorem tag_95_13 : caps95.tagTest 13 := by decide +kernel
theorem tag_95_14 : caps95.tagTest 14 := by decide +kernel
theorem tag_95_15 : caps95.tagTest 15 := by decide +kernel
theorem tag_95_16 : caps95.tagTest 16 := by decide +kernel
theorem tag_95_17 : caps95.tagTest 17 := by decide +kernel
theorem tag_95_18 : caps95.tagTest 18 := by decide +kernel
theorem tag_95_19 : caps95.tagTest 19 := by decide +kernel
theorem tag_95_20 : caps95.tagTest 20 := by decide +kernel
theorem tag_95_21 : caps95.tagTest 21 := by decide +kernel
theorem stay_95_8 : fast95.test 8 := by decide +kernel
theorem stay_95_9 : fast95.test 9 := by decide +kernel
theorem stay_95_10 : fast95.test 10 := by decide +kernel
theorem stay_95_11 : fast95.test 11 := by decide +kernel
theorem stay_95_12 : fast95.test 12 := by decide +kernel
theorem stay_95_13 : fast95.test 13 := by decide +kernel
theorem stay_95_14 : fast95.test 14 := by decide +kernel
theorem stay_95_15 : fast95.test 15 := by decide +kernel
theorem stay_95_16 : fast95.test 16 := by decide +kernel
theorem stay_95_17 : fast95.test 17 := by decide +kernel
theorem stay_95_18 : fast95.test 18 := by decide +kernel
theorem stay_95_19 : fast95.test 19 := by decide +kernel
theorem stay_95_20 : fast95.test 20 := by decide +kernel
theorem stay_95_21 : fast95.test 21 := by decide +kernel

theorem checked95 : Certified caps95 := by
  refine ⟨lines95,idle95,vectors95,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps95.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_95_8,tag_95_9,tag_95_10,tag_95_11,tag_95_12,tag_95_13,tag_95_14,
      tag_95_15,tag_95_16,tag_95_17,tag_95_18,tag_95_19,tag_95_20,tag_95_21,by simp⟩
  · apply checkStay table95
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast95.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_95_8,stay_95_9,stay_95_10,stay_95_11,stay_95_12,stay_95_13,stay_95_14,
      stay_95_15,stay_95_16,stay_95_17,stay_95_18,stay_95_19,stay_95_20,stay_95_21,by simp⟩

#print axioms checked95
end Erdos151.Cap21.Limit.StepFour
