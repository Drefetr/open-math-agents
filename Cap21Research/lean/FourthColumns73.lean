import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle73 : plan73.idleLine := by decide +kernel
theorem lines73 : caps73.side := by decide +kernel
theorem vectors73 : plan73.vectors := by decide +kernel
theorem table73 : fast73.checked := by decide +kernel

theorem tag_73_8 : caps73.tagTest 8 := by decide +kernel
theorem tag_73_9 : caps73.tagTest 9 := by decide +kernel
theorem tag_73_10 : caps73.tagTest 10 := by decide +kernel
theorem tag_73_11 : caps73.tagTest 11 := by decide +kernel
theorem tag_73_12 : caps73.tagTest 12 := by decide +kernel
theorem tag_73_13 : caps73.tagTest 13 := by decide +kernel
theorem tag_73_14 : caps73.tagTest 14 := by decide +kernel
theorem tag_73_15 : caps73.tagTest 15 := by decide +kernel
theorem tag_73_16 : caps73.tagTest 16 := by decide +kernel
theorem tag_73_17 : caps73.tagTest 17 := by decide +kernel
theorem tag_73_18 : caps73.tagTest 18 := by decide +kernel
theorem tag_73_19 : caps73.tagTest 19 := by decide +kernel
theorem tag_73_20 : caps73.tagTest 20 := by decide +kernel
theorem tag_73_21 : caps73.tagTest 21 := by decide +kernel
theorem stay_73_8 : fast73.test 8 := by decide +kernel
theorem stay_73_9 : fast73.test 9 := by decide +kernel
theorem stay_73_10 : fast73.test 10 := by decide +kernel
theorem stay_73_11 : fast73.test 11 := by decide +kernel
theorem stay_73_12 : fast73.test 12 := by decide +kernel
theorem stay_73_13 : fast73.test 13 := by decide +kernel
theorem stay_73_14 : fast73.test 14 := by decide +kernel
theorem stay_73_15 : fast73.test 15 := by decide +kernel
theorem stay_73_16 : fast73.test 16 := by decide +kernel
theorem stay_73_17 : fast73.test 17 := by decide +kernel
theorem stay_73_18 : fast73.test 18 := by decide +kernel
theorem stay_73_19 : fast73.test 19 := by decide +kernel
theorem stay_73_20 : fast73.test 20 := by decide +kernel
theorem stay_73_21 : fast73.test 21 := by decide +kernel

theorem checked73 : Certified caps73 := by
  refine ⟨lines73,idle73,vectors73,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps73.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_73_8,tag_73_9,tag_73_10,tag_73_11,tag_73_12,tag_73_13,tag_73_14,
      tag_73_15,tag_73_16,tag_73_17,tag_73_18,tag_73_19,tag_73_20,tag_73_21,by simp⟩
  · apply checkStay table73
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast73.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_73_8,stay_73_9,stay_73_10,stay_73_11,stay_73_12,stay_73_13,stay_73_14,
      stay_73_15,stay_73_16,stay_73_17,stay_73_18,stay_73_19,stay_73_20,stay_73_21,by simp⟩

#print axioms checked73
end Erdos151.Cap21.Limit.StepFour
