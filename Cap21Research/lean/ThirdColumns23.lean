import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle23 : plan23.idleLine := by decide +kernel
theorem lines23 : caps23.side := by decide +kernel
theorem vectors23 : plan23.vectors := by decide +kernel
theorem table23 : fast23.checked := by decide +kernel

theorem tag_23_8 : caps23.tagTest 8 := by decide +kernel
theorem tag_23_9 : caps23.tagTest 9 := by decide +kernel
theorem tag_23_10 : caps23.tagTest 10 := by decide +kernel
theorem tag_23_11 : caps23.tagTest 11 := by decide +kernel
theorem tag_23_12 : caps23.tagTest 12 := by decide +kernel
theorem tag_23_13 : caps23.tagTest 13 := by decide +kernel
theorem tag_23_14 : caps23.tagTest 14 := by decide +kernel
theorem tag_23_15 : caps23.tagTest 15 := by decide +kernel
theorem tag_23_16 : caps23.tagTest 16 := by decide +kernel
theorem tag_23_17 : caps23.tagTest 17 := by decide +kernel
theorem tag_23_18 : caps23.tagTest 18 := by decide +kernel
theorem tag_23_19 : caps23.tagTest 19 := by decide +kernel
theorem tag_23_20 : caps23.tagTest 20 := by decide +kernel
theorem tag_23_21 : caps23.tagTest 21 := by decide +kernel
theorem stay_23_8 : fast23.test 8 := by decide +kernel
theorem stay_23_9 : fast23.test 9 := by decide +kernel
theorem stay_23_10 : fast23.test 10 := by decide +kernel
theorem stay_23_11 : fast23.test 11 := by decide +kernel
theorem stay_23_12 : fast23.test 12 := by decide +kernel
theorem stay_23_13 : fast23.test 13 := by decide +kernel
theorem stay_23_14 : fast23.test 14 := by decide +kernel
theorem stay_23_15 : fast23.test 15 := by decide +kernel
theorem stay_23_16 : fast23.test 16 := by decide +kernel
theorem stay_23_17 : fast23.test 17 := by decide +kernel
theorem stay_23_18 : fast23.test 18 := by decide +kernel
theorem stay_23_19 : fast23.test 19 := by decide +kernel
theorem stay_23_20 : fast23.test 20 := by decide +kernel
theorem stay_23_21 : fast23.test 21 := by decide +kernel

theorem checked23 : Certified caps23 := by
  refine ⟨lines23,idle23,vectors23,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps23.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_23_8,tag_23_9,tag_23_10,tag_23_11,tag_23_12,tag_23_13,tag_23_14,
      tag_23_15,tag_23_16,tag_23_17,tag_23_18,tag_23_19,tag_23_20,tag_23_21,by simp⟩
  · apply checkStay table23
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast23.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_23_8,stay_23_9,stay_23_10,stay_23_11,stay_23_12,stay_23_13,stay_23_14,
      stay_23_15,stay_23_16,stay_23_17,stay_23_18,stay_23_19,stay_23_20,stay_23_21,by simp⟩

#print axioms checked23
end Erdos151.Cap21.Limit.StepThree
