import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle54 : plan54.idleLine := by decide +kernel
theorem lines54 : caps54.side := by decide +kernel
theorem vectors54 : plan54.vectors := by decide +kernel
theorem table54 : fast54.checked := by decide +kernel

theorem tag_54_8 : caps54.tagTest 8 := by decide +kernel
theorem tag_54_9 : caps54.tagTest 9 := by decide +kernel
theorem tag_54_10 : caps54.tagTest 10 := by decide +kernel
theorem tag_54_11 : caps54.tagTest 11 := by decide +kernel
theorem tag_54_12 : caps54.tagTest 12 := by decide +kernel
theorem tag_54_13 : caps54.tagTest 13 := by decide +kernel
theorem tag_54_14 : caps54.tagTest 14 := by decide +kernel
theorem tag_54_15 : caps54.tagTest 15 := by decide +kernel
theorem tag_54_16 : caps54.tagTest 16 := by decide +kernel
theorem tag_54_17 : caps54.tagTest 17 := by decide +kernel
theorem tag_54_18 : caps54.tagTest 18 := by decide +kernel
theorem tag_54_19 : caps54.tagTest 19 := by decide +kernel
theorem tag_54_20 : caps54.tagTest 20 := by decide +kernel
theorem tag_54_21 : caps54.tagTest 21 := by decide +kernel
theorem stay_54_8 : fast54.test 8 := by decide +kernel
theorem stay_54_9 : fast54.test 9 := by decide +kernel
theorem stay_54_10 : fast54.test 10 := by decide +kernel
theorem stay_54_11 : fast54.test 11 := by decide +kernel
theorem stay_54_12 : fast54.test 12 := by decide +kernel
theorem stay_54_13 : fast54.test 13 := by decide +kernel
theorem stay_54_14 : fast54.test 14 := by decide +kernel
theorem stay_54_15 : fast54.test 15 := by decide +kernel
theorem stay_54_16 : fast54.test 16 := by decide +kernel
theorem stay_54_17 : fast54.test 17 := by decide +kernel
theorem stay_54_18 : fast54.test 18 := by decide +kernel
theorem stay_54_19 : fast54.test 19 := by decide +kernel
theorem stay_54_20 : fast54.test 20 := by decide +kernel
theorem stay_54_21 : fast54.test 21 := by decide +kernel

theorem checked54 : Certified caps54 := by
  refine ⟨lines54,idle54,vectors54,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps54.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_54_8,tag_54_9,tag_54_10,tag_54_11,tag_54_12,tag_54_13,tag_54_14,
      tag_54_15,tag_54_16,tag_54_17,tag_54_18,tag_54_19,tag_54_20,tag_54_21,by simp⟩
  · apply checkStay table54
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast54.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_54_8,stay_54_9,stay_54_10,stay_54_11,stay_54_12,stay_54_13,stay_54_14,
      stay_54_15,stay_54_16,stay_54_17,stay_54_18,stay_54_19,stay_54_20,stay_54_21,by simp⟩

#print axioms checked54
end Erdos151.Cap21.Limit.StepThree
