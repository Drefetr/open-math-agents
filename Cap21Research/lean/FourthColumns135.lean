import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle135 : plan135.idleLine := by decide +kernel
theorem lines135 : caps135.side := by decide +kernel
theorem vectors135 : plan135.vectors := by decide +kernel
theorem table135 : fast135.checked := by decide +kernel

theorem tag_135_8 : caps135.tagTest 8 := by decide +kernel
theorem tag_135_9 : caps135.tagTest 9 := by decide +kernel
theorem tag_135_10 : caps135.tagTest 10 := by decide +kernel
theorem tag_135_11 : caps135.tagTest 11 := by decide +kernel
theorem tag_135_12 : caps135.tagTest 12 := by decide +kernel
theorem tag_135_13 : caps135.tagTest 13 := by decide +kernel
theorem tag_135_14 : caps135.tagTest 14 := by decide +kernel
theorem tag_135_15 : caps135.tagTest 15 := by decide +kernel
theorem tag_135_16 : caps135.tagTest 16 := by decide +kernel
theorem tag_135_17 : caps135.tagTest 17 := by decide +kernel
theorem tag_135_18 : caps135.tagTest 18 := by decide +kernel
theorem tag_135_19 : caps135.tagTest 19 := by decide +kernel
theorem tag_135_20 : caps135.tagTest 20 := by decide +kernel
theorem tag_135_21 : caps135.tagTest 21 := by decide +kernel
theorem stay_135_8 : fast135.test 8 := by decide +kernel
theorem stay_135_9 : fast135.test 9 := by decide +kernel
theorem stay_135_10 : fast135.test 10 := by decide +kernel
theorem stay_135_11 : fast135.test 11 := by decide +kernel
theorem stay_135_12 : fast135.test 12 := by decide +kernel
theorem stay_135_13 : fast135.test 13 := by decide +kernel
theorem stay_135_14 : fast135.test 14 := by decide +kernel
theorem stay_135_15 : fast135.test 15 := by decide +kernel
theorem stay_135_16 : fast135.test 16 := by decide +kernel
theorem stay_135_17 : fast135.test 17 := by decide +kernel
theorem stay_135_18 : fast135.test 18 := by decide +kernel
theorem stay_135_19 : fast135.test 19 := by decide +kernel
theorem stay_135_20 : fast135.test 20 := by decide +kernel
theorem stay_135_21 : fast135.test 21 := by decide +kernel

theorem checked135 : Certified caps135 := by
  refine ⟨lines135,idle135,vectors135,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps135.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_135_8,tag_135_9,tag_135_10,tag_135_11,tag_135_12,tag_135_13,tag_135_14,
      tag_135_15,tag_135_16,tag_135_17,tag_135_18,tag_135_19,tag_135_20,tag_135_21,by simp⟩
  · apply checkStay table135
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast135.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_135_8,stay_135_9,stay_135_10,stay_135_11,stay_135_12,stay_135_13,stay_135_14,
      stay_135_15,stay_135_16,stay_135_17,stay_135_18,stay_135_19,stay_135_20,stay_135_21,by simp⟩

#print axioms checked135
end Erdos151.Cap21.Limit.StepFour
