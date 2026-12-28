import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle65 : plan65.idleLine := by decide +kernel
theorem lines65 : caps65.side := by decide +kernel
theorem vectors65 : plan65.vectors := by decide +kernel
theorem table65 : fast65.checked := by decide +kernel

theorem tag_65_8 : caps65.tagTest 8 := by decide +kernel
theorem tag_65_9 : caps65.tagTest 9 := by decide +kernel
theorem tag_65_10 : caps65.tagTest 10 := by decide +kernel
theorem tag_65_11 : caps65.tagTest 11 := by decide +kernel
theorem tag_65_12 : caps65.tagTest 12 := by decide +kernel
theorem tag_65_13 : caps65.tagTest 13 := by decide +kernel
theorem tag_65_14 : caps65.tagTest 14 := by decide +kernel
theorem tag_65_15 : caps65.tagTest 15 := by decide +kernel
theorem tag_65_16 : caps65.tagTest 16 := by decide +kernel
theorem tag_65_17 : caps65.tagTest 17 := by decide +kernel
theorem tag_65_18 : caps65.tagTest 18 := by decide +kernel
theorem tag_65_19 : caps65.tagTest 19 := by decide +kernel
theorem tag_65_20 : caps65.tagTest 20 := by decide +kernel
theorem tag_65_21 : caps65.tagTest 21 := by decide +kernel
theorem stay_65_8 : fast65.test 8 := by decide +kernel
theorem stay_65_9 : fast65.test 9 := by decide +kernel
theorem stay_65_10 : fast65.test 10 := by decide +kernel
theorem stay_65_11 : fast65.test 11 := by decide +kernel
theorem stay_65_12 : fast65.test 12 := by decide +kernel
theorem stay_65_13 : fast65.test 13 := by decide +kernel
theorem stay_65_14 : fast65.test 14 := by decide +kernel
theorem stay_65_15 : fast65.test 15 := by decide +kernel
theorem stay_65_16 : fast65.test 16 := by decide +kernel
theorem stay_65_17 : fast65.test 17 := by decide +kernel
theorem stay_65_18 : fast65.test 18 := by decide +kernel
theorem stay_65_19 : fast65.test 19 := by decide +kernel
theorem stay_65_20 : fast65.test 20 := by decide +kernel
theorem stay_65_21 : fast65.test 21 := by decide +kernel

theorem checked65 : Certified caps65 := by
  refine ⟨lines65,idle65,vectors65,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps65.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_65_8,tag_65_9,tag_65_10,tag_65_11,tag_65_12,tag_65_13,tag_65_14,
      tag_65_15,tag_65_16,tag_65_17,tag_65_18,tag_65_19,tag_65_20,tag_65_21,by simp⟩
  · apply checkStay table65
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast65.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_65_8,stay_65_9,stay_65_10,stay_65_11,stay_65_12,stay_65_13,stay_65_14,
      stay_65_15,stay_65_16,stay_65_17,stay_65_18,stay_65_19,stay_65_20,stay_65_21,by simp⟩

#print axioms checked65
end Erdos151.Cap21.Limit.StepFour
