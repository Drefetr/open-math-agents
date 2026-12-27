import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle24 : plan24.idleLine := by decide +kernel
theorem lines24 : caps24.side := by decide +kernel
theorem vectors24 : plan24.vectors := by decide +kernel
theorem table24 : fast24.checked := by decide +kernel

theorem tag_24_8 : caps24.tagTest 8 := by decide +kernel
theorem tag_24_9 : caps24.tagTest 9 := by decide +kernel
theorem tag_24_10 : caps24.tagTest 10 := by decide +kernel
theorem tag_24_11 : caps24.tagTest 11 := by decide +kernel
theorem tag_24_12 : caps24.tagTest 12 := by decide +kernel
theorem tag_24_13 : caps24.tagTest 13 := by decide +kernel
theorem tag_24_14 : caps24.tagTest 14 := by decide +kernel
theorem tag_24_15 : caps24.tagTest 15 := by decide +kernel
theorem tag_24_16 : caps24.tagTest 16 := by decide +kernel
theorem tag_24_17 : caps24.tagTest 17 := by decide +kernel
theorem tag_24_18 : caps24.tagTest 18 := by decide +kernel
theorem tag_24_19 : caps24.tagTest 19 := by decide +kernel
theorem tag_24_20 : caps24.tagTest 20 := by decide +kernel
theorem tag_24_21 : caps24.tagTest 21 := by decide +kernel
theorem stay_24_8 : fast24.test 8 := by decide +kernel
theorem stay_24_9 : fast24.test 9 := by decide +kernel
theorem stay_24_10 : fast24.test 10 := by decide +kernel
theorem stay_24_11 : fast24.test 11 := by decide +kernel
theorem stay_24_12 : fast24.test 12 := by decide +kernel
theorem stay_24_13 : fast24.test 13 := by decide +kernel
theorem stay_24_14 : fast24.test 14 := by decide +kernel
theorem stay_24_15 : fast24.test 15 := by decide +kernel
theorem stay_24_16 : fast24.test 16 := by decide +kernel
theorem stay_24_17 : fast24.test 17 := by decide +kernel
theorem stay_24_18 : fast24.test 18 := by decide +kernel
theorem stay_24_19 : fast24.test 19 := by decide +kernel
theorem stay_24_20 : fast24.test 20 := by decide +kernel
theorem stay_24_21 : fast24.test 21 := by decide +kernel

theorem checked24 : Certified caps24 := by
  refine ⟨lines24,idle24,vectors24,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps24.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_24_8,tag_24_9,tag_24_10,tag_24_11,tag_24_12,tag_24_13,tag_24_14,
      tag_24_15,tag_24_16,tag_24_17,tag_24_18,tag_24_19,tag_24_20,tag_24_21,by simp⟩
  · apply checkStay table24
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast24.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_24_8,stay_24_9,stay_24_10,stay_24_11,stay_24_12,stay_24_13,stay_24_14,
      stay_24_15,stay_24_16,stay_24_17,stay_24_18,stay_24_19,stay_24_20,stay_24_21,by simp⟩

#print axioms checked24
end Erdos151.Cap21.Limit.StepThree
