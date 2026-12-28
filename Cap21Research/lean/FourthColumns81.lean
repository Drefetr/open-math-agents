import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle81 : plan81.idleLine := by decide +kernel
theorem lines81 : caps81.side := by decide +kernel
theorem vectors81 : plan81.vectors := by decide +kernel
theorem table81 : fast81.checked := by decide +kernel

theorem tag_81_8 : caps81.tagTest 8 := by decide +kernel
theorem tag_81_9 : caps81.tagTest 9 := by decide +kernel
theorem tag_81_10 : caps81.tagTest 10 := by decide +kernel
theorem tag_81_11 : caps81.tagTest 11 := by decide +kernel
theorem tag_81_12 : caps81.tagTest 12 := by decide +kernel
theorem tag_81_13 : caps81.tagTest 13 := by decide +kernel
theorem tag_81_14 : caps81.tagTest 14 := by decide +kernel
theorem tag_81_15 : caps81.tagTest 15 := by decide +kernel
theorem tag_81_16 : caps81.tagTest 16 := by decide +kernel
theorem tag_81_17 : caps81.tagTest 17 := by decide +kernel
theorem tag_81_18 : caps81.tagTest 18 := by decide +kernel
theorem tag_81_19 : caps81.tagTest 19 := by decide +kernel
theorem tag_81_20 : caps81.tagTest 20 := by decide +kernel
theorem tag_81_21 : caps81.tagTest 21 := by decide +kernel
theorem stay_81_8 : fast81.test 8 := by decide +kernel
theorem stay_81_9 : fast81.test 9 := by decide +kernel
theorem stay_81_10 : fast81.test 10 := by decide +kernel
theorem stay_81_11 : fast81.test 11 := by decide +kernel
theorem stay_81_12 : fast81.test 12 := by decide +kernel
theorem stay_81_13 : fast81.test 13 := by decide +kernel
theorem stay_81_14 : fast81.test 14 := by decide +kernel
theorem stay_81_15 : fast81.test 15 := by decide +kernel
theorem stay_81_16 : fast81.test 16 := by decide +kernel
theorem stay_81_17 : fast81.test 17 := by decide +kernel
theorem stay_81_18 : fast81.test 18 := by decide +kernel
theorem stay_81_19 : fast81.test 19 := by decide +kernel
theorem stay_81_20 : fast81.test 20 := by decide +kernel
theorem stay_81_21 : fast81.test 21 := by decide +kernel

theorem checked81 : Certified caps81 := by
  refine ⟨lines81,idle81,vectors81,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps81.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_81_8,tag_81_9,tag_81_10,tag_81_11,tag_81_12,tag_81_13,tag_81_14,
      tag_81_15,tag_81_16,tag_81_17,tag_81_18,tag_81_19,tag_81_20,tag_81_21,by simp⟩
  · apply checkStay table81
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast81.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_81_8,stay_81_9,stay_81_10,stay_81_11,stay_81_12,stay_81_13,stay_81_14,
      stay_81_15,stay_81_16,stay_81_17,stay_81_18,stay_81_19,stay_81_20,stay_81_21,by simp⟩

#print axioms checked81
end Erdos151.Cap21.Limit.StepFour
