import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle4 : plan4.idleLine := by decide +kernel
theorem lines4 : caps4.side := by decide +kernel
theorem vectors4 : plan4.vectors := by decide +kernel
theorem table4 : fast4.checked := by decide +kernel

theorem tag_4_8 : caps4.tagTest 8 := by decide +kernel
theorem tag_4_9 : caps4.tagTest 9 := by decide +kernel
theorem tag_4_10 : caps4.tagTest 10 := by decide +kernel
theorem tag_4_11 : caps4.tagTest 11 := by decide +kernel
theorem tag_4_12 : caps4.tagTest 12 := by decide +kernel
theorem tag_4_13 : caps4.tagTest 13 := by decide +kernel
theorem tag_4_14 : caps4.tagTest 14 := by decide +kernel
theorem tag_4_15 : caps4.tagTest 15 := by decide +kernel
theorem tag_4_16 : caps4.tagTest 16 := by decide +kernel
theorem tag_4_17 : caps4.tagTest 17 := by decide +kernel
theorem tag_4_18 : caps4.tagTest 18 := by decide +kernel
theorem tag_4_19 : caps4.tagTest 19 := by decide +kernel
theorem tag_4_20 : caps4.tagTest 20 := by decide +kernel
theorem tag_4_21 : caps4.tagTest 21 := by decide +kernel
theorem stay_4_8 : fast4.test 8 := by decide +kernel
theorem stay_4_9 : fast4.test 9 := by decide +kernel
theorem stay_4_10 : fast4.test 10 := by decide +kernel
theorem stay_4_11 : fast4.test 11 := by decide +kernel
theorem stay_4_12 : fast4.test 12 := by decide +kernel
theorem stay_4_13 : fast4.test 13 := by decide +kernel
theorem stay_4_14 : fast4.test 14 := by decide +kernel
theorem stay_4_15 : fast4.test 15 := by decide +kernel
theorem stay_4_16 : fast4.test 16 := by decide +kernel
theorem stay_4_17 : fast4.test 17 := by decide +kernel
theorem stay_4_18 : fast4.test 18 := by decide +kernel
theorem stay_4_19 : fast4.test 19 := by decide +kernel
theorem stay_4_20 : fast4.test 20 := by decide +kernel
theorem stay_4_21 : fast4.test 21 := by decide +kernel

theorem checked4 : Certified caps4 := by
  refine ⟨lines4,idle4,vectors4,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps4.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_4_8,tag_4_9,tag_4_10,tag_4_11,tag_4_12,tag_4_13,tag_4_14,
      tag_4_15,tag_4_16,tag_4_17,tag_4_18,tag_4_19,tag_4_20,tag_4_21,by simp⟩
  · apply checkStay table4
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast4.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_4_8,stay_4_9,stay_4_10,stay_4_11,stay_4_12,stay_4_13,stay_4_14,
      stay_4_15,stay_4_16,stay_4_17,stay_4_18,stay_4_19,stay_4_20,stay_4_21,by simp⟩

#print axioms checked4
end Erdos151.Cap21.Limit.StepThree
