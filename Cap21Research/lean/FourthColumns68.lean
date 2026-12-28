import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle68 : plan68.idleLine := by decide +kernel
theorem lines68 : caps68.side := by decide +kernel
theorem vectors68 : plan68.vectors := by decide +kernel
theorem table68 : fast68.checked := by decide +kernel

theorem tag_68_8 : caps68.tagTest 8 := by decide +kernel
theorem tag_68_9 : caps68.tagTest 9 := by decide +kernel
theorem tag_68_10 : caps68.tagTest 10 := by decide +kernel
theorem tag_68_11 : caps68.tagTest 11 := by decide +kernel
theorem tag_68_12 : caps68.tagTest 12 := by decide +kernel
theorem tag_68_13 : caps68.tagTest 13 := by decide +kernel
theorem tag_68_14 : caps68.tagTest 14 := by decide +kernel
theorem tag_68_15 : caps68.tagTest 15 := by decide +kernel
theorem tag_68_16 : caps68.tagTest 16 := by decide +kernel
theorem tag_68_17 : caps68.tagTest 17 := by decide +kernel
theorem tag_68_18 : caps68.tagTest 18 := by decide +kernel
theorem tag_68_19 : caps68.tagTest 19 := by decide +kernel
theorem tag_68_20 : caps68.tagTest 20 := by decide +kernel
theorem tag_68_21 : caps68.tagTest 21 := by decide +kernel
theorem stay_68_8 : fast68.test 8 := by decide +kernel
theorem stay_68_9 : fast68.test 9 := by decide +kernel
theorem stay_68_10 : fast68.test 10 := by decide +kernel
theorem stay_68_11 : fast68.test 11 := by decide +kernel
theorem stay_68_12 : fast68.test 12 := by decide +kernel
theorem stay_68_13 : fast68.test 13 := by decide +kernel
theorem stay_68_14 : fast68.test 14 := by decide +kernel
theorem stay_68_15 : fast68.test 15 := by decide +kernel
theorem stay_68_16 : fast68.test 16 := by decide +kernel
theorem stay_68_17 : fast68.test 17 := by decide +kernel
theorem stay_68_18 : fast68.test 18 := by decide +kernel
theorem stay_68_19 : fast68.test 19 := by decide +kernel
theorem stay_68_20 : fast68.test 20 := by decide +kernel
theorem stay_68_21 : fast68.test 21 := by decide +kernel

theorem checked68 : Certified caps68 := by
  refine ⟨lines68,idle68,vectors68,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps68.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_68_8,tag_68_9,tag_68_10,tag_68_11,tag_68_12,tag_68_13,tag_68_14,
      tag_68_15,tag_68_16,tag_68_17,tag_68_18,tag_68_19,tag_68_20,tag_68_21,by simp⟩
  · apply checkStay table68
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast68.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_68_8,stay_68_9,stay_68_10,stay_68_11,stay_68_12,stay_68_13,stay_68_14,
      stay_68_15,stay_68_16,stay_68_17,stay_68_18,stay_68_19,stay_68_20,stay_68_21,by simp⟩

#print axioms checked68
end Erdos151.Cap21.Limit.StepFour
