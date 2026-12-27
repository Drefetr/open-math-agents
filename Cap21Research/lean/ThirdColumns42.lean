import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle42 : plan42.idleLine := by decide +kernel
theorem lines42 : caps42.side := by decide +kernel
theorem vectors42 : plan42.vectors := by decide +kernel
theorem table42 : fast42.checked := by decide +kernel

theorem tag_42_8 : caps42.tagTest 8 := by decide +kernel
theorem tag_42_9 : caps42.tagTest 9 := by decide +kernel
theorem tag_42_10 : caps42.tagTest 10 := by decide +kernel
theorem tag_42_11 : caps42.tagTest 11 := by decide +kernel
theorem tag_42_12 : caps42.tagTest 12 := by decide +kernel
theorem tag_42_13 : caps42.tagTest 13 := by decide +kernel
theorem tag_42_14 : caps42.tagTest 14 := by decide +kernel
theorem tag_42_15 : caps42.tagTest 15 := by decide +kernel
theorem tag_42_16 : caps42.tagTest 16 := by decide +kernel
theorem tag_42_17 : caps42.tagTest 17 := by decide +kernel
theorem tag_42_18 : caps42.tagTest 18 := by decide +kernel
theorem tag_42_19 : caps42.tagTest 19 := by decide +kernel
theorem tag_42_20 : caps42.tagTest 20 := by decide +kernel
theorem tag_42_21 : caps42.tagTest 21 := by decide +kernel
theorem stay_42_8 : fast42.test 8 := by decide +kernel
theorem stay_42_9 : fast42.test 9 := by decide +kernel
theorem stay_42_10 : fast42.test 10 := by decide +kernel
theorem stay_42_11 : fast42.test 11 := by decide +kernel
theorem stay_42_12 : fast42.test 12 := by decide +kernel
theorem stay_42_13 : fast42.test 13 := by decide +kernel
theorem stay_42_14 : fast42.test 14 := by decide +kernel
theorem stay_42_15 : fast42.test 15 := by decide +kernel
theorem stay_42_16 : fast42.test 16 := by decide +kernel
theorem stay_42_17 : fast42.test 17 := by decide +kernel
theorem stay_42_18 : fast42.test 18 := by decide +kernel
theorem stay_42_19 : fast42.test 19 := by decide +kernel
theorem stay_42_20 : fast42.test 20 := by decide +kernel
theorem stay_42_21 : fast42.test 21 := by decide +kernel

theorem checked42 : Certified caps42 := by
  refine ⟨lines42,idle42,vectors42,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps42.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_42_8,tag_42_9,tag_42_10,tag_42_11,tag_42_12,tag_42_13,tag_42_14,
      tag_42_15,tag_42_16,tag_42_17,tag_42_18,tag_42_19,tag_42_20,tag_42_21,by simp⟩
  · apply checkStay table42
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast42.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_42_8,stay_42_9,stay_42_10,stay_42_11,stay_42_12,stay_42_13,stay_42_14,
      stay_42_15,stay_42_16,stay_42_17,stay_42_18,stay_42_19,stay_42_20,stay_42_21,by simp⟩

#print axioms checked42
end Erdos151.Cap21.Limit.StepThree
