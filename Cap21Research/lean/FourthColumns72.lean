import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle72 : plan72.idleLine := by decide +kernel
theorem lines72 : caps72.side := by decide +kernel
theorem vectors72 : plan72.vectors := by decide +kernel
theorem table72 : fast72.checked := by decide +kernel

theorem tag_72_8 : caps72.tagTest 8 := by decide +kernel
theorem tag_72_9 : caps72.tagTest 9 := by decide +kernel
theorem tag_72_10 : caps72.tagTest 10 := by decide +kernel
theorem tag_72_11 : caps72.tagTest 11 := by decide +kernel
theorem tag_72_12 : caps72.tagTest 12 := by decide +kernel
theorem tag_72_13 : caps72.tagTest 13 := by decide +kernel
theorem tag_72_14 : caps72.tagTest 14 := by decide +kernel
theorem tag_72_15 : caps72.tagTest 15 := by decide +kernel
theorem tag_72_16 : caps72.tagTest 16 := by decide +kernel
theorem tag_72_17 : caps72.tagTest 17 := by decide +kernel
theorem tag_72_18 : caps72.tagTest 18 := by decide +kernel
theorem tag_72_19 : caps72.tagTest 19 := by decide +kernel
theorem tag_72_20 : caps72.tagTest 20 := by decide +kernel
theorem tag_72_21 : caps72.tagTest 21 := by decide +kernel
theorem stay_72_8 : fast72.test 8 := by decide +kernel
theorem stay_72_9 : fast72.test 9 := by decide +kernel
theorem stay_72_10 : fast72.test 10 := by decide +kernel
theorem stay_72_11 : fast72.test 11 := by decide +kernel
theorem stay_72_12 : fast72.test 12 := by decide +kernel
theorem stay_72_13 : fast72.test 13 := by decide +kernel
theorem stay_72_14 : fast72.test 14 := by decide +kernel
theorem stay_72_15 : fast72.test 15 := by decide +kernel
theorem stay_72_16 : fast72.test 16 := by decide +kernel
theorem stay_72_17 : fast72.test 17 := by decide +kernel
theorem stay_72_18 : fast72.test 18 := by decide +kernel
theorem stay_72_19 : fast72.test 19 := by decide +kernel
theorem stay_72_20 : fast72.test 20 := by decide +kernel
theorem stay_72_21 : fast72.test 21 := by decide +kernel

theorem checked72 : Certified caps72 := by
  refine ⟨lines72,idle72,vectors72,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps72.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_72_8,tag_72_9,tag_72_10,tag_72_11,tag_72_12,tag_72_13,tag_72_14,
      tag_72_15,tag_72_16,tag_72_17,tag_72_18,tag_72_19,tag_72_20,tag_72_21,by simp⟩
  · apply checkStay table72
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast72.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_72_8,stay_72_9,stay_72_10,stay_72_11,stay_72_12,stay_72_13,stay_72_14,
      stay_72_15,stay_72_16,stay_72_17,stay_72_18,stay_72_19,stay_72_20,stay_72_21,by simp⟩

#print axioms checked72
end Erdos151.Cap21.Limit.StepFour
