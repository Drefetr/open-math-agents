import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle77 : plan77.idleLine := by decide +kernel
theorem lines77 : caps77.side := by decide +kernel
theorem vectors77 : plan77.vectors := by decide +kernel
theorem table77 : fast77.checked := by decide +kernel

theorem tag_77_8 : caps77.tagTest 8 := by decide +kernel
theorem tag_77_9 : caps77.tagTest 9 := by decide +kernel
theorem tag_77_10 : caps77.tagTest 10 := by decide +kernel
theorem tag_77_11 : caps77.tagTest 11 := by decide +kernel
theorem tag_77_12 : caps77.tagTest 12 := by decide +kernel
theorem tag_77_13 : caps77.tagTest 13 := by decide +kernel
theorem tag_77_14 : caps77.tagTest 14 := by decide +kernel
theorem tag_77_15 : caps77.tagTest 15 := by decide +kernel
theorem tag_77_16 : caps77.tagTest 16 := by decide +kernel
theorem tag_77_17 : caps77.tagTest 17 := by decide +kernel
theorem tag_77_18 : caps77.tagTest 18 := by decide +kernel
theorem tag_77_19 : caps77.tagTest 19 := by decide +kernel
theorem tag_77_20 : caps77.tagTest 20 := by decide +kernel
theorem tag_77_21 : caps77.tagTest 21 := by decide +kernel
theorem stay_77_8 : fast77.test 8 := by decide +kernel
theorem stay_77_9 : fast77.test 9 := by decide +kernel
theorem stay_77_10 : fast77.test 10 := by decide +kernel
theorem stay_77_11 : fast77.test 11 := by decide +kernel
theorem stay_77_12 : fast77.test 12 := by decide +kernel
theorem stay_77_13 : fast77.test 13 := by decide +kernel
theorem stay_77_14 : fast77.test 14 := by decide +kernel
theorem stay_77_15 : fast77.test 15 := by decide +kernel
theorem stay_77_16 : fast77.test 16 := by decide +kernel
theorem stay_77_17 : fast77.test 17 := by decide +kernel
theorem stay_77_18 : fast77.test 18 := by decide +kernel
theorem stay_77_19 : fast77.test 19 := by decide +kernel
theorem stay_77_20 : fast77.test 20 := by decide +kernel
theorem stay_77_21 : fast77.test 21 := by decide +kernel

theorem checked77 : Certified caps77 := by
  refine ⟨lines77,idle77,vectors77,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps77.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_77_8,tag_77_9,tag_77_10,tag_77_11,tag_77_12,tag_77_13,tag_77_14,
      tag_77_15,tag_77_16,tag_77_17,tag_77_18,tag_77_19,tag_77_20,tag_77_21,by simp⟩
  · apply checkStay table77
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast77.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_77_8,stay_77_9,stay_77_10,stay_77_11,stay_77_12,stay_77_13,stay_77_14,
      stay_77_15,stay_77_16,stay_77_17,stay_77_18,stay_77_19,stay_77_20,stay_77_21,by simp⟩

#print axioms checked77
end Erdos151.Cap21.Limit.StepFour
