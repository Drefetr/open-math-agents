import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle2 : plan2.idleLine := by decide +kernel
theorem lines2 : caps2.side := by decide +kernel
theorem vectors2 : plan2.vectors := by decide +kernel
theorem table2 : fast2.checked := by decide +kernel

theorem tag_2_8 : caps2.tagTest 8 := by decide +kernel
theorem tag_2_9 : caps2.tagTest 9 := by decide +kernel
theorem tag_2_10 : caps2.tagTest 10 := by decide +kernel
theorem tag_2_11 : caps2.tagTest 11 := by decide +kernel
theorem tag_2_12 : caps2.tagTest 12 := by decide +kernel
theorem tag_2_13 : caps2.tagTest 13 := by decide +kernel
theorem tag_2_14 : caps2.tagTest 14 := by decide +kernel
theorem tag_2_15 : caps2.tagTest 15 := by decide +kernel
theorem tag_2_16 : caps2.tagTest 16 := by decide +kernel
theorem tag_2_17 : caps2.tagTest 17 := by decide +kernel
theorem tag_2_18 : caps2.tagTest 18 := by decide +kernel
theorem tag_2_19 : caps2.tagTest 19 := by decide +kernel
theorem tag_2_20 : caps2.tagTest 20 := by decide +kernel
theorem tag_2_21 : caps2.tagTest 21 := by decide +kernel
theorem stay_2_8 : fast2.test 8 := by decide +kernel
theorem stay_2_9 : fast2.test 9 := by decide +kernel
theorem stay_2_10 : fast2.test 10 := by decide +kernel
theorem stay_2_11 : fast2.test 11 := by decide +kernel
theorem stay_2_12 : fast2.test 12 := by decide +kernel
theorem stay_2_13 : fast2.test 13 := by decide +kernel
theorem stay_2_14 : fast2.test 14 := by decide +kernel
theorem stay_2_15 : fast2.test 15 := by decide +kernel
theorem stay_2_16 : fast2.test 16 := by decide +kernel
theorem stay_2_17 : fast2.test 17 := by decide +kernel
theorem stay_2_18 : fast2.test 18 := by decide +kernel
theorem stay_2_19 : fast2.test 19 := by decide +kernel
theorem stay_2_20 : fast2.test 20 := by decide +kernel
theorem stay_2_21 : fast2.test 21 := by decide +kernel

theorem checked2 : Certified caps2 := by
  refine ⟨lines2,idle2,vectors2,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps2.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_2_8,tag_2_9,tag_2_10,tag_2_11,tag_2_12,tag_2_13,tag_2_14,
      tag_2_15,tag_2_16,tag_2_17,tag_2_18,tag_2_19,tag_2_20,tag_2_21,by simp⟩
  · apply checkStay table2
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast2.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_2_8,stay_2_9,stay_2_10,stay_2_11,stay_2_12,stay_2_13,stay_2_14,
      stay_2_15,stay_2_16,stay_2_17,stay_2_18,stay_2_19,stay_2_20,stay_2_21,by simp⟩

#print axioms checked2
end Erdos151.Cap21.Limit.StepThree
