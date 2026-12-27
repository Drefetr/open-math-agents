import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle26 : plan26.idleLine := by decide +kernel
theorem lines26 : caps26.side := by decide +kernel
theorem vectors26 : plan26.vectors := by decide +kernel
theorem table26 : fast26.checked := by decide +kernel

theorem tag_26_8 : caps26.tagTest 8 := by decide +kernel
theorem tag_26_9 : caps26.tagTest 9 := by decide +kernel
theorem tag_26_10 : caps26.tagTest 10 := by decide +kernel
theorem tag_26_11 : caps26.tagTest 11 := by decide +kernel
theorem tag_26_12 : caps26.tagTest 12 := by decide +kernel
theorem tag_26_13 : caps26.tagTest 13 := by decide +kernel
theorem tag_26_14 : caps26.tagTest 14 := by decide +kernel
theorem tag_26_15 : caps26.tagTest 15 := by decide +kernel
theorem tag_26_16 : caps26.tagTest 16 := by decide +kernel
theorem tag_26_17 : caps26.tagTest 17 := by decide +kernel
theorem tag_26_18 : caps26.tagTest 18 := by decide +kernel
theorem tag_26_19 : caps26.tagTest 19 := by decide +kernel
theorem tag_26_20 : caps26.tagTest 20 := by decide +kernel
theorem tag_26_21 : caps26.tagTest 21 := by decide +kernel
theorem stay_26_8 : fast26.test 8 := by decide +kernel
theorem stay_26_9 : fast26.test 9 := by decide +kernel
theorem stay_26_10 : fast26.test 10 := by decide +kernel
theorem stay_26_11 : fast26.test 11 := by decide +kernel
theorem stay_26_12 : fast26.test 12 := by decide +kernel
theorem stay_26_13 : fast26.test 13 := by decide +kernel
theorem stay_26_14 : fast26.test 14 := by decide +kernel
theorem stay_26_15 : fast26.test 15 := by decide +kernel
theorem stay_26_16 : fast26.test 16 := by decide +kernel
theorem stay_26_17 : fast26.test 17 := by decide +kernel
theorem stay_26_18 : fast26.test 18 := by decide +kernel
theorem stay_26_19 : fast26.test 19 := by decide +kernel
theorem stay_26_20 : fast26.test 20 := by decide +kernel
theorem stay_26_21 : fast26.test 21 := by decide +kernel

theorem checked26 : Certified caps26 := by
  refine ⟨lines26,idle26,vectors26,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps26.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_26_8,tag_26_9,tag_26_10,tag_26_11,tag_26_12,tag_26_13,tag_26_14,
      tag_26_15,tag_26_16,tag_26_17,tag_26_18,tag_26_19,tag_26_20,tag_26_21,by simp⟩
  · apply checkStay table26
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast26.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_26_8,stay_26_9,stay_26_10,stay_26_11,stay_26_12,stay_26_13,stay_26_14,
      stay_26_15,stay_26_16,stay_26_17,stay_26_18,stay_26_19,stay_26_20,stay_26_21,by simp⟩

#print axioms checked26
end Erdos151.Cap21.Limit.StepThree
