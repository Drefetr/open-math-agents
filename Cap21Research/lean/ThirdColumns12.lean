import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle12 : plan12.idleLine := by decide +kernel
theorem lines12 : caps12.side := by decide +kernel
theorem vectors12 : plan12.vectors := by decide +kernel
theorem table12 : fast12.checked := by decide +kernel

theorem tag_12_8 : caps12.tagTest 8 := by decide +kernel
theorem tag_12_9 : caps12.tagTest 9 := by decide +kernel
theorem tag_12_10 : caps12.tagTest 10 := by decide +kernel
theorem tag_12_11 : caps12.tagTest 11 := by decide +kernel
theorem tag_12_12 : caps12.tagTest 12 := by decide +kernel
theorem tag_12_13 : caps12.tagTest 13 := by decide +kernel
theorem tag_12_14 : caps12.tagTest 14 := by decide +kernel
theorem tag_12_15 : caps12.tagTest 15 := by decide +kernel
theorem tag_12_16 : caps12.tagTest 16 := by decide +kernel
theorem tag_12_17 : caps12.tagTest 17 := by decide +kernel
theorem tag_12_18 : caps12.tagTest 18 := by decide +kernel
theorem tag_12_19 : caps12.tagTest 19 := by decide +kernel
theorem tag_12_20 : caps12.tagTest 20 := by decide +kernel
theorem tag_12_21 : caps12.tagTest 21 := by decide +kernel
theorem stay_12_8 : fast12.test 8 := by decide +kernel
theorem stay_12_9 : fast12.test 9 := by decide +kernel
theorem stay_12_10 : fast12.test 10 := by decide +kernel
theorem stay_12_11 : fast12.test 11 := by decide +kernel
theorem stay_12_12 : fast12.test 12 := by decide +kernel
theorem stay_12_13 : fast12.test 13 := by decide +kernel
theorem stay_12_14 : fast12.test 14 := by decide +kernel
theorem stay_12_15 : fast12.test 15 := by decide +kernel
theorem stay_12_16 : fast12.test 16 := by decide +kernel
theorem stay_12_17 : fast12.test 17 := by decide +kernel
theorem stay_12_18 : fast12.test 18 := by decide +kernel
theorem stay_12_19 : fast12.test 19 := by decide +kernel
theorem stay_12_20 : fast12.test 20 := by decide +kernel
theorem stay_12_21 : fast12.test 21 := by decide +kernel

theorem checked12 : Certified caps12 := by
  refine ⟨lines12,idle12,vectors12,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps12.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_12_8,tag_12_9,tag_12_10,tag_12_11,tag_12_12,tag_12_13,tag_12_14,
      tag_12_15,tag_12_16,tag_12_17,tag_12_18,tag_12_19,tag_12_20,tag_12_21,by simp⟩
  · apply checkStay table12
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast12.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_12_8,stay_12_9,stay_12_10,stay_12_11,stay_12_12,stay_12_13,stay_12_14,
      stay_12_15,stay_12_16,stay_12_17,stay_12_18,stay_12_19,stay_12_20,stay_12_21,by simp⟩

#print axioms checked12
end Erdos151.Cap21.Limit.StepThree
