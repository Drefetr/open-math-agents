import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle16 : plan16.idleLine := by decide +kernel
theorem lines16 : caps16.side := by decide +kernel
theorem vectors16 : plan16.vectors := by decide +kernel
theorem table16 : fast16.checked := by decide +kernel

theorem tag_16_8 : caps16.tagTest 8 := by decide +kernel
theorem tag_16_9 : caps16.tagTest 9 := by decide +kernel
theorem tag_16_10 : caps16.tagTest 10 := by decide +kernel
theorem tag_16_11 : caps16.tagTest 11 := by decide +kernel
theorem tag_16_12 : caps16.tagTest 12 := by decide +kernel
theorem tag_16_13 : caps16.tagTest 13 := by decide +kernel
theorem tag_16_14 : caps16.tagTest 14 := by decide +kernel
theorem tag_16_15 : caps16.tagTest 15 := by decide +kernel
theorem tag_16_16 : caps16.tagTest 16 := by decide +kernel
theorem tag_16_17 : caps16.tagTest 17 := by decide +kernel
theorem tag_16_18 : caps16.tagTest 18 := by decide +kernel
theorem tag_16_19 : caps16.tagTest 19 := by decide +kernel
theorem tag_16_20 : caps16.tagTest 20 := by decide +kernel
theorem tag_16_21 : caps16.tagTest 21 := by decide +kernel
theorem stay_16_8 : fast16.test 8 := by decide +kernel
theorem stay_16_9 : fast16.test 9 := by decide +kernel
theorem stay_16_10 : fast16.test 10 := by decide +kernel
theorem stay_16_11 : fast16.test 11 := by decide +kernel
theorem stay_16_12 : fast16.test 12 := by decide +kernel
theorem stay_16_13 : fast16.test 13 := by decide +kernel
theorem stay_16_14 : fast16.test 14 := by decide +kernel
theorem stay_16_15 : fast16.test 15 := by decide +kernel
theorem stay_16_16 : fast16.test 16 := by decide +kernel
theorem stay_16_17 : fast16.test 17 := by decide +kernel
theorem stay_16_18 : fast16.test 18 := by decide +kernel
theorem stay_16_19 : fast16.test 19 := by decide +kernel
theorem stay_16_20 : fast16.test 20 := by decide +kernel
theorem stay_16_21 : fast16.test 21 := by decide +kernel

theorem checked16 : Certified caps16 := by
  refine ⟨lines16,idle16,vectors16,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps16.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_16_8,tag_16_9,tag_16_10,tag_16_11,tag_16_12,tag_16_13,tag_16_14,
      tag_16_15,tag_16_16,tag_16_17,tag_16_18,tag_16_19,tag_16_20,tag_16_21,by simp⟩
  · apply checkStay table16
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast16.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_16_8,stay_16_9,stay_16_10,stay_16_11,stay_16_12,stay_16_13,stay_16_14,
      stay_16_15,stay_16_16,stay_16_17,stay_16_18,stay_16_19,stay_16_20,stay_16_21,by simp⟩

#print axioms checked16
end Erdos151.Cap21.Limit.StepThree
