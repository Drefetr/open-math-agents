import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle31 : plan31.idleLine := by decide +kernel
theorem lines31 : caps31.side := by decide +kernel
theorem vectors31 : plan31.vectors := by decide +kernel
theorem table31 : fast31.checked := by decide +kernel

theorem tag_31_8 : caps31.tagTest 8 := by decide +kernel
theorem tag_31_9 : caps31.tagTest 9 := by decide +kernel
theorem tag_31_10 : caps31.tagTest 10 := by decide +kernel
theorem tag_31_11 : caps31.tagTest 11 := by decide +kernel
theorem tag_31_12 : caps31.tagTest 12 := by decide +kernel
theorem tag_31_13 : caps31.tagTest 13 := by decide +kernel
theorem tag_31_14 : caps31.tagTest 14 := by decide +kernel
theorem tag_31_15 : caps31.tagTest 15 := by decide +kernel
theorem tag_31_16 : caps31.tagTest 16 := by decide +kernel
theorem tag_31_17 : caps31.tagTest 17 := by decide +kernel
theorem tag_31_18 : caps31.tagTest 18 := by decide +kernel
theorem tag_31_19 : caps31.tagTest 19 := by decide +kernel
theorem tag_31_20 : caps31.tagTest 20 := by decide +kernel
theorem tag_31_21 : caps31.tagTest 21 := by decide +kernel
theorem stay_31_8 : fast31.test 8 := by decide +kernel
theorem stay_31_9 : fast31.test 9 := by decide +kernel
theorem stay_31_10 : fast31.test 10 := by decide +kernel
theorem stay_31_11 : fast31.test 11 := by decide +kernel
theorem stay_31_12 : fast31.test 12 := by decide +kernel
theorem stay_31_13 : fast31.test 13 := by decide +kernel
theorem stay_31_14 : fast31.test 14 := by decide +kernel
theorem stay_31_15 : fast31.test 15 := by decide +kernel
theorem stay_31_16 : fast31.test 16 := by decide +kernel
theorem stay_31_17 : fast31.test 17 := by decide +kernel
theorem stay_31_18 : fast31.test 18 := by decide +kernel
theorem stay_31_19 : fast31.test 19 := by decide +kernel
theorem stay_31_20 : fast31.test 20 := by decide +kernel
theorem stay_31_21 : fast31.test 21 := by decide +kernel

theorem checked31 : Certified caps31 := by
  refine ⟨lines31,idle31,vectors31,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps31.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_31_8,tag_31_9,tag_31_10,tag_31_11,tag_31_12,tag_31_13,tag_31_14,
      tag_31_15,tag_31_16,tag_31_17,tag_31_18,tag_31_19,tag_31_20,tag_31_21,by simp⟩
  · apply checkStay table31
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast31.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_31_8,stay_31_9,stay_31_10,stay_31_11,stay_31_12,stay_31_13,stay_31_14,
      stay_31_15,stay_31_16,stay_31_17,stay_31_18,stay_31_19,stay_31_20,stay_31_21,by simp⟩

#print axioms checked31
end Erdos151.Cap21.Limit.StepThree
