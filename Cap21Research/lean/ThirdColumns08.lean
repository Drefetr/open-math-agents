import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle8 : plan8.idleLine := by decide +kernel
theorem lines8 : caps8.side := by decide +kernel
theorem vectors8 : plan8.vectors := by decide +kernel
theorem table8 : fast8.checked := by decide +kernel

theorem tag_8_8 : caps8.tagTest 8 := by decide +kernel
theorem tag_8_9 : caps8.tagTest 9 := by decide +kernel
theorem tag_8_10 : caps8.tagTest 10 := by decide +kernel
theorem tag_8_11 : caps8.tagTest 11 := by decide +kernel
theorem tag_8_12 : caps8.tagTest 12 := by decide +kernel
theorem tag_8_13 : caps8.tagTest 13 := by decide +kernel
theorem tag_8_14 : caps8.tagTest 14 := by decide +kernel
theorem tag_8_15 : caps8.tagTest 15 := by decide +kernel
theorem tag_8_16 : caps8.tagTest 16 := by decide +kernel
theorem tag_8_17 : caps8.tagTest 17 := by decide +kernel
theorem tag_8_18 : caps8.tagTest 18 := by decide +kernel
theorem tag_8_19 : caps8.tagTest 19 := by decide +kernel
theorem tag_8_20 : caps8.tagTest 20 := by decide +kernel
theorem tag_8_21 : caps8.tagTest 21 := by decide +kernel
theorem stay_8_8 : fast8.test 8 := by decide +kernel
theorem stay_8_9 : fast8.test 9 := by decide +kernel
theorem stay_8_10 : fast8.test 10 := by decide +kernel
theorem stay_8_11 : fast8.test 11 := by decide +kernel
theorem stay_8_12 : fast8.test 12 := by decide +kernel
theorem stay_8_13 : fast8.test 13 := by decide +kernel
theorem stay_8_14 : fast8.test 14 := by decide +kernel
theorem stay_8_15 : fast8.test 15 := by decide +kernel
theorem stay_8_16 : fast8.test 16 := by decide +kernel
theorem stay_8_17 : fast8.test 17 := by decide +kernel
theorem stay_8_18 : fast8.test 18 := by decide +kernel
theorem stay_8_19 : fast8.test 19 := by decide +kernel
theorem stay_8_20 : fast8.test 20 := by decide +kernel
theorem stay_8_21 : fast8.test 21 := by decide +kernel

theorem checked8 : Certified caps8 := by
  refine ⟨lines8,idle8,vectors8,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps8.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_8_8,tag_8_9,tag_8_10,tag_8_11,tag_8_12,tag_8_13,tag_8_14,
      tag_8_15,tag_8_16,tag_8_17,tag_8_18,tag_8_19,tag_8_20,tag_8_21,by simp⟩
  · apply checkStay table8
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast8.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_8_8,stay_8_9,stay_8_10,stay_8_11,stay_8_12,stay_8_13,stay_8_14,
      stay_8_15,stay_8_16,stay_8_17,stay_8_18,stay_8_19,stay_8_20,stay_8_21,by simp⟩

#print axioms checked8
end Erdos151.Cap21.Limit.StepThree
