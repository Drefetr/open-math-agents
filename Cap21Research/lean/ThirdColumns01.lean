import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle1 : plan1.idleLine := by decide +kernel
theorem lines1 : caps1.side := by decide +kernel
theorem vectors1 : plan1.vectors := by decide +kernel
theorem table1 : fast1.checked := by decide +kernel

theorem tag_1_8 : caps1.tagTest 8 := by decide +kernel
theorem tag_1_9 : caps1.tagTest 9 := by decide +kernel
theorem tag_1_10 : caps1.tagTest 10 := by decide +kernel
theorem tag_1_11 : caps1.tagTest 11 := by decide +kernel
theorem tag_1_12 : caps1.tagTest 12 := by decide +kernel
theorem tag_1_13 : caps1.tagTest 13 := by decide +kernel
theorem tag_1_14 : caps1.tagTest 14 := by decide +kernel
theorem tag_1_15 : caps1.tagTest 15 := by decide +kernel
theorem tag_1_16 : caps1.tagTest 16 := by decide +kernel
theorem tag_1_17 : caps1.tagTest 17 := by decide +kernel
theorem tag_1_18 : caps1.tagTest 18 := by decide +kernel
theorem tag_1_19 : caps1.tagTest 19 := by decide +kernel
theorem tag_1_20 : caps1.tagTest 20 := by decide +kernel
theorem tag_1_21 : caps1.tagTest 21 := by decide +kernel
theorem stay_1_8 : fast1.test 8 := by decide +kernel
theorem stay_1_9 : fast1.test 9 := by decide +kernel
theorem stay_1_10 : fast1.test 10 := by decide +kernel
theorem stay_1_11 : fast1.test 11 := by decide +kernel
theorem stay_1_12 : fast1.test 12 := by decide +kernel
theorem stay_1_13 : fast1.test 13 := by decide +kernel
theorem stay_1_14 : fast1.test 14 := by decide +kernel
theorem stay_1_15 : fast1.test 15 := by decide +kernel
theorem stay_1_16 : fast1.test 16 := by decide +kernel
theorem stay_1_17 : fast1.test 17 := by decide +kernel
theorem stay_1_18 : fast1.test 18 := by decide +kernel
theorem stay_1_19 : fast1.test 19 := by decide +kernel
theorem stay_1_20 : fast1.test 20 := by decide +kernel
theorem stay_1_21 : fast1.test 21 := by decide +kernel

theorem checked1 : Certified caps1 := by
  refine ⟨lines1,idle1,vectors1,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps1.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_1_8,tag_1_9,tag_1_10,tag_1_11,tag_1_12,tag_1_13,tag_1_14,
      tag_1_15,tag_1_16,tag_1_17,tag_1_18,tag_1_19,tag_1_20,tag_1_21,by simp⟩
  · apply checkStay table1
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast1.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_1_8,stay_1_9,stay_1_10,stay_1_11,stay_1_12,stay_1_13,stay_1_14,
      stay_1_15,stay_1_16,stay_1_17,stay_1_18,stay_1_19,stay_1_20,stay_1_21,by simp⟩

#print axioms checked1
end Erdos151.Cap21.Limit.StepThree
