import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle57 : plan57.idleLine := by decide +kernel
theorem lines57 : caps57.side := by decide +kernel
theorem vectors57 : plan57.vectors := by decide +kernel
theorem table57 : fast57.checked := by decide +kernel

theorem tag_57_8 : caps57.tagTest 8 := by decide +kernel
theorem tag_57_9 : caps57.tagTest 9 := by decide +kernel
theorem tag_57_10 : caps57.tagTest 10 := by decide +kernel
theorem tag_57_11 : caps57.tagTest 11 := by decide +kernel
theorem tag_57_12 : caps57.tagTest 12 := by decide +kernel
theorem tag_57_13 : caps57.tagTest 13 := by decide +kernel
theorem tag_57_14 : caps57.tagTest 14 := by decide +kernel
theorem tag_57_15 : caps57.tagTest 15 := by decide +kernel
theorem tag_57_16 : caps57.tagTest 16 := by decide +kernel
theorem tag_57_17 : caps57.tagTest 17 := by decide +kernel
theorem tag_57_18 : caps57.tagTest 18 := by decide +kernel
theorem tag_57_19 : caps57.tagTest 19 := by decide +kernel
theorem tag_57_20 : caps57.tagTest 20 := by decide +kernel
theorem tag_57_21 : caps57.tagTest 21 := by decide +kernel
theorem stay_57_8 : fast57.test 8 := by decide +kernel
theorem stay_57_9 : fast57.test 9 := by decide +kernel
theorem stay_57_10 : fast57.test 10 := by decide +kernel
theorem stay_57_11 : fast57.test 11 := by decide +kernel
theorem stay_57_12 : fast57.test 12 := by decide +kernel
theorem stay_57_13 : fast57.test 13 := by decide +kernel
theorem stay_57_14 : fast57.test 14 := by decide +kernel
theorem stay_57_15 : fast57.test 15 := by decide +kernel
theorem stay_57_16 : fast57.test 16 := by decide +kernel
theorem stay_57_17 : fast57.test 17 := by decide +kernel
theorem stay_57_18 : fast57.test 18 := by decide +kernel
theorem stay_57_19 : fast57.test 19 := by decide +kernel
theorem stay_57_20 : fast57.test 20 := by decide +kernel
theorem stay_57_21 : fast57.test 21 := by decide +kernel

theorem checked57 : Certified caps57 := by
  refine ⟨lines57,idle57,vectors57,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps57.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_57_8,tag_57_9,tag_57_10,tag_57_11,tag_57_12,tag_57_13,tag_57_14,
      tag_57_15,tag_57_16,tag_57_17,tag_57_18,tag_57_19,tag_57_20,tag_57_21,by simp⟩
  · apply checkStay table57
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast57.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_57_8,stay_57_9,stay_57_10,stay_57_11,stay_57_12,stay_57_13,stay_57_14,
      stay_57_15,stay_57_16,stay_57_17,stay_57_18,stay_57_19,stay_57_20,stay_57_21,by simp⟩

#print axioms checked57
end Erdos151.Cap21.Limit.StepThree
