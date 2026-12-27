import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle51 : plan51.idleLine := by decide +kernel
theorem lines51 : caps51.side := by decide +kernel
theorem vectors51 : plan51.vectors := by decide +kernel
theorem table51 : fast51.checked := by decide +kernel

theorem tag_51_8 : caps51.tagTest 8 := by decide +kernel
theorem tag_51_9 : caps51.tagTest 9 := by decide +kernel
theorem tag_51_10 : caps51.tagTest 10 := by decide +kernel
theorem tag_51_11 : caps51.tagTest 11 := by decide +kernel
theorem tag_51_12 : caps51.tagTest 12 := by decide +kernel
theorem tag_51_13 : caps51.tagTest 13 := by decide +kernel
theorem tag_51_14 : caps51.tagTest 14 := by decide +kernel
theorem tag_51_15 : caps51.tagTest 15 := by decide +kernel
theorem tag_51_16 : caps51.tagTest 16 := by decide +kernel
theorem tag_51_17 : caps51.tagTest 17 := by decide +kernel
theorem tag_51_18 : caps51.tagTest 18 := by decide +kernel
theorem tag_51_19 : caps51.tagTest 19 := by decide +kernel
theorem tag_51_20 : caps51.tagTest 20 := by decide +kernel
theorem tag_51_21 : caps51.tagTest 21 := by decide +kernel
theorem stay_51_8 : fast51.test 8 := by decide +kernel
theorem stay_51_9 : fast51.test 9 := by decide +kernel
theorem stay_51_10 : fast51.test 10 := by decide +kernel
theorem stay_51_11 : fast51.test 11 := by decide +kernel
theorem stay_51_12 : fast51.test 12 := by decide +kernel
theorem stay_51_13 : fast51.test 13 := by decide +kernel
theorem stay_51_14 : fast51.test 14 := by decide +kernel
theorem stay_51_15 : fast51.test 15 := by decide +kernel
theorem stay_51_16 : fast51.test 16 := by decide +kernel
theorem stay_51_17 : fast51.test 17 := by decide +kernel
theorem stay_51_18 : fast51.test 18 := by decide +kernel
theorem stay_51_19 : fast51.test 19 := by decide +kernel
theorem stay_51_20 : fast51.test 20 := by decide +kernel
theorem stay_51_21 : fast51.test 21 := by decide +kernel

theorem checked51 : Certified caps51 := by
  refine ⟨lines51,idle51,vectors51,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps51.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_51_8,tag_51_9,tag_51_10,tag_51_11,tag_51_12,tag_51_13,tag_51_14,
      tag_51_15,tag_51_16,tag_51_17,tag_51_18,tag_51_19,tag_51_20,tag_51_21,by simp⟩
  · apply checkStay table51
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast51.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_51_8,stay_51_9,stay_51_10,stay_51_11,stay_51_12,stay_51_13,stay_51_14,
      stay_51_15,stay_51_16,stay_51_17,stay_51_18,stay_51_19,stay_51_20,stay_51_21,by simp⟩

#print axioms checked51
end Erdos151.Cap21.Limit.StepThree
