import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle105 : plan105.idleLine := by decide +kernel
theorem lines105 : caps105.side := by decide +kernel
theorem vectors105 : plan105.vectors := by decide +kernel
theorem table105 : fast105.checked := by decide +kernel

theorem tag_105_8 : caps105.tagTest 8 := by decide +kernel
theorem tag_105_9 : caps105.tagTest 9 := by decide +kernel
theorem tag_105_10 : caps105.tagTest 10 := by decide +kernel
theorem tag_105_11 : caps105.tagTest 11 := by decide +kernel
theorem tag_105_12 : caps105.tagTest 12 := by decide +kernel
theorem tag_105_13 : caps105.tagTest 13 := by decide +kernel
theorem tag_105_14 : caps105.tagTest 14 := by decide +kernel
theorem tag_105_15 : caps105.tagTest 15 := by decide +kernel
theorem tag_105_16 : caps105.tagTest 16 := by decide +kernel
theorem tag_105_17 : caps105.tagTest 17 := by decide +kernel
theorem tag_105_18 : caps105.tagTest 18 := by decide +kernel
theorem tag_105_19 : caps105.tagTest 19 := by decide +kernel
theorem tag_105_20 : caps105.tagTest 20 := by decide +kernel
theorem tag_105_21 : caps105.tagTest 21 := by decide +kernel
theorem stay_105_8 : fast105.test 8 := by decide +kernel
theorem stay_105_9 : fast105.test 9 := by decide +kernel
theorem stay_105_10 : fast105.test 10 := by decide +kernel
theorem stay_105_11 : fast105.test 11 := by decide +kernel
theorem stay_105_12 : fast105.test 12 := by decide +kernel
theorem stay_105_13 : fast105.test 13 := by decide +kernel
theorem stay_105_14 : fast105.test 14 := by decide +kernel
theorem stay_105_15 : fast105.test 15 := by decide +kernel
theorem stay_105_16 : fast105.test 16 := by decide +kernel
theorem stay_105_17 : fast105.test 17 := by decide +kernel
theorem stay_105_18 : fast105.test 18 := by decide +kernel
theorem stay_105_19 : fast105.test 19 := by decide +kernel
theorem stay_105_20 : fast105.test 20 := by decide +kernel
theorem stay_105_21 : fast105.test 21 := by decide +kernel

theorem checked105 : Certified caps105 := by
  refine ⟨lines105,idle105,vectors105,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps105.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_105_8,tag_105_9,tag_105_10,tag_105_11,tag_105_12,tag_105_13,tag_105_14,
      tag_105_15,tag_105_16,tag_105_17,tag_105_18,tag_105_19,tag_105_20,tag_105_21,by simp⟩
  · apply checkStay table105
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast105.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_105_8,stay_105_9,stay_105_10,stay_105_11,stay_105_12,stay_105_13,stay_105_14,
      stay_105_15,stay_105_16,stay_105_17,stay_105_18,stay_105_19,stay_105_20,stay_105_21,by simp⟩

#print axioms checked105
end Erdos151.Cap21.Limit.StepFour
