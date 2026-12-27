import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle35 : plan35.idleLine := by decide +kernel
theorem lines35 : caps35.side := by decide +kernel
theorem vectors35 : plan35.vectors := by decide +kernel
theorem table35 : fast35.checked := by decide +kernel

theorem tag_35_8 : caps35.tagTest 8 := by decide +kernel
theorem tag_35_9 : caps35.tagTest 9 := by decide +kernel
theorem tag_35_10 : caps35.tagTest 10 := by decide +kernel
theorem tag_35_11 : caps35.tagTest 11 := by decide +kernel
theorem tag_35_12 : caps35.tagTest 12 := by decide +kernel
theorem tag_35_13 : caps35.tagTest 13 := by decide +kernel
theorem tag_35_14 : caps35.tagTest 14 := by decide +kernel
theorem tag_35_15 : caps35.tagTest 15 := by decide +kernel
theorem tag_35_16 : caps35.tagTest 16 := by decide +kernel
theorem tag_35_17 : caps35.tagTest 17 := by decide +kernel
theorem tag_35_18 : caps35.tagTest 18 := by decide +kernel
theorem tag_35_19 : caps35.tagTest 19 := by decide +kernel
theorem tag_35_20 : caps35.tagTest 20 := by decide +kernel
theorem tag_35_21 : caps35.tagTest 21 := by decide +kernel
theorem stay_35_8 : fast35.test 8 := by decide +kernel
theorem stay_35_9 : fast35.test 9 := by decide +kernel
theorem stay_35_10 : fast35.test 10 := by decide +kernel
theorem stay_35_11 : fast35.test 11 := by decide +kernel
theorem stay_35_12 : fast35.test 12 := by decide +kernel
theorem stay_35_13 : fast35.test 13 := by decide +kernel
theorem stay_35_14 : fast35.test 14 := by decide +kernel
theorem stay_35_15 : fast35.test 15 := by decide +kernel
theorem stay_35_16 : fast35.test 16 := by decide +kernel
theorem stay_35_17 : fast35.test 17 := by decide +kernel
theorem stay_35_18 : fast35.test 18 := by decide +kernel
theorem stay_35_19 : fast35.test 19 := by decide +kernel
theorem stay_35_20 : fast35.test 20 := by decide +kernel
theorem stay_35_21 : fast35.test 21 := by decide +kernel

theorem checked35 : Certified caps35 := by
  refine ⟨lines35,idle35,vectors35,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps35.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_35_8,tag_35_9,tag_35_10,tag_35_11,tag_35_12,tag_35_13,tag_35_14,
      tag_35_15,tag_35_16,tag_35_17,tag_35_18,tag_35_19,tag_35_20,tag_35_21,by simp⟩
  · apply checkStay table35
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast35.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_35_8,stay_35_9,stay_35_10,stay_35_11,stay_35_12,stay_35_13,stay_35_14,
      stay_35_15,stay_35_16,stay_35_17,stay_35_18,stay_35_19,stay_35_20,stay_35_21,by simp⟩

#print axioms checked35
end Erdos151.Cap21.Limit.StepThree
