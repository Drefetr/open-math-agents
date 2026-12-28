import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle74 : plan74.idleLine := by decide +kernel
theorem lines74 : caps74.side := by decide +kernel
theorem vectors74 : plan74.vectors := by decide +kernel
theorem table74 : fast74.checked := by decide +kernel

theorem tag_74_8 : caps74.tagTest 8 := by decide +kernel
theorem tag_74_9 : caps74.tagTest 9 := by decide +kernel
theorem tag_74_10 : caps74.tagTest 10 := by decide +kernel
theorem tag_74_11 : caps74.tagTest 11 := by decide +kernel
theorem tag_74_12 : caps74.tagTest 12 := by decide +kernel
theorem tag_74_13 : caps74.tagTest 13 := by decide +kernel
theorem tag_74_14 : caps74.tagTest 14 := by decide +kernel
theorem tag_74_15 : caps74.tagTest 15 := by decide +kernel
theorem tag_74_16 : caps74.tagTest 16 := by decide +kernel
theorem tag_74_17 : caps74.tagTest 17 := by decide +kernel
theorem tag_74_18 : caps74.tagTest 18 := by decide +kernel
theorem tag_74_19 : caps74.tagTest 19 := by decide +kernel
theorem tag_74_20 : caps74.tagTest 20 := by decide +kernel
theorem tag_74_21 : caps74.tagTest 21 := by decide +kernel
theorem stay_74_8 : fast74.test 8 := by decide +kernel
theorem stay_74_9 : fast74.test 9 := by decide +kernel
theorem stay_74_10 : fast74.test 10 := by decide +kernel
theorem stay_74_11 : fast74.test 11 := by decide +kernel
theorem stay_74_12 : fast74.test 12 := by decide +kernel
theorem stay_74_13 : fast74.test 13 := by decide +kernel
theorem stay_74_14 : fast74.test 14 := by decide +kernel
theorem stay_74_15 : fast74.test 15 := by decide +kernel
theorem stay_74_16 : fast74.test 16 := by decide +kernel
theorem stay_74_17 : fast74.test 17 := by decide +kernel
theorem stay_74_18 : fast74.test 18 := by decide +kernel
theorem stay_74_19 : fast74.test 19 := by decide +kernel
theorem stay_74_20 : fast74.test 20 := by decide +kernel
theorem stay_74_21 : fast74.test 21 := by decide +kernel

theorem checked74 : Certified caps74 := by
  refine ⟨lines74,idle74,vectors74,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps74.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_74_8,tag_74_9,tag_74_10,tag_74_11,tag_74_12,tag_74_13,tag_74_14,
      tag_74_15,tag_74_16,tag_74_17,tag_74_18,tag_74_19,tag_74_20,tag_74_21,by simp⟩
  · apply checkStay table74
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast74.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_74_8,stay_74_9,stay_74_10,stay_74_11,stay_74_12,stay_74_13,stay_74_14,
      stay_74_15,stay_74_16,stay_74_17,stay_74_18,stay_74_19,stay_74_20,stay_74_21,by simp⟩

#print axioms checked74
end Erdos151.Cap21.Limit.StepFour
