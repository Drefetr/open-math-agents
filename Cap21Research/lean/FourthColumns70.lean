import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle70 : plan70.idleLine := by decide +kernel
theorem lines70 : caps70.side := by decide +kernel
theorem vectors70 : plan70.vectors := by decide +kernel
theorem table70 : fast70.checked := by decide +kernel

theorem tag_70_8 : caps70.tagTest 8 := by decide +kernel
theorem tag_70_9 : caps70.tagTest 9 := by decide +kernel
theorem tag_70_10 : caps70.tagTest 10 := by decide +kernel
theorem tag_70_11 : caps70.tagTest 11 := by decide +kernel
theorem tag_70_12 : caps70.tagTest 12 := by decide +kernel
theorem tag_70_13 : caps70.tagTest 13 := by decide +kernel
theorem tag_70_14 : caps70.tagTest 14 := by decide +kernel
theorem tag_70_15 : caps70.tagTest 15 := by decide +kernel
theorem tag_70_16 : caps70.tagTest 16 := by decide +kernel
theorem tag_70_17 : caps70.tagTest 17 := by decide +kernel
theorem tag_70_18 : caps70.tagTest 18 := by decide +kernel
theorem tag_70_19 : caps70.tagTest 19 := by decide +kernel
theorem tag_70_20 : caps70.tagTest 20 := by decide +kernel
theorem tag_70_21 : caps70.tagTest 21 := by decide +kernel
theorem stay_70_8 : fast70.test 8 := by decide +kernel
theorem stay_70_9 : fast70.test 9 := by decide +kernel
theorem stay_70_10 : fast70.test 10 := by decide +kernel
theorem stay_70_11 : fast70.test 11 := by decide +kernel
theorem stay_70_12 : fast70.test 12 := by decide +kernel
theorem stay_70_13 : fast70.test 13 := by decide +kernel
theorem stay_70_14 : fast70.test 14 := by decide +kernel
theorem stay_70_15 : fast70.test 15 := by decide +kernel
theorem stay_70_16 : fast70.test 16 := by decide +kernel
theorem stay_70_17 : fast70.test 17 := by decide +kernel
theorem stay_70_18 : fast70.test 18 := by decide +kernel
theorem stay_70_19 : fast70.test 19 := by decide +kernel
theorem stay_70_20 : fast70.test 20 := by decide +kernel
theorem stay_70_21 : fast70.test 21 := by decide +kernel

theorem checked70 : Certified caps70 := by
  refine ⟨lines70,idle70,vectors70,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps70.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_70_8,tag_70_9,tag_70_10,tag_70_11,tag_70_12,tag_70_13,tag_70_14,
      tag_70_15,tag_70_16,tag_70_17,tag_70_18,tag_70_19,tag_70_20,tag_70_21,by simp⟩
  · apply checkStay table70
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast70.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_70_8,stay_70_9,stay_70_10,stay_70_11,stay_70_12,stay_70_13,stay_70_14,
      stay_70_15,stay_70_16,stay_70_17,stay_70_18,stay_70_19,stay_70_20,stay_70_21,by simp⟩

#print axioms checked70
end Erdos151.Cap21.Limit.StepFour
