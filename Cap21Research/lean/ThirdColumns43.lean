import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle43 : plan43.idleLine := by decide +kernel
theorem lines43 : caps43.side := by decide +kernel
theorem vectors43 : plan43.vectors := by decide +kernel
theorem table43 : fast43.checked := by decide +kernel

theorem tag_43_8 : caps43.tagTest 8 := by decide +kernel
theorem tag_43_9 : caps43.tagTest 9 := by decide +kernel
theorem tag_43_10 : caps43.tagTest 10 := by decide +kernel
theorem tag_43_11 : caps43.tagTest 11 := by decide +kernel
theorem tag_43_12 : caps43.tagTest 12 := by decide +kernel
theorem tag_43_13 : caps43.tagTest 13 := by decide +kernel
theorem tag_43_14 : caps43.tagTest 14 := by decide +kernel
theorem tag_43_15 : caps43.tagTest 15 := by decide +kernel
theorem tag_43_16 : caps43.tagTest 16 := by decide +kernel
theorem tag_43_17 : caps43.tagTest 17 := by decide +kernel
theorem tag_43_18 : caps43.tagTest 18 := by decide +kernel
theorem tag_43_19 : caps43.tagTest 19 := by decide +kernel
theorem tag_43_20 : caps43.tagTest 20 := by decide +kernel
theorem tag_43_21 : caps43.tagTest 21 := by decide +kernel
theorem stay_43_8 : fast43.test 8 := by decide +kernel
theorem stay_43_9 : fast43.test 9 := by decide +kernel
theorem stay_43_10 : fast43.test 10 := by decide +kernel
theorem stay_43_11 : fast43.test 11 := by decide +kernel
theorem stay_43_12 : fast43.test 12 := by decide +kernel
theorem stay_43_13 : fast43.test 13 := by decide +kernel
theorem stay_43_14 : fast43.test 14 := by decide +kernel
theorem stay_43_15 : fast43.test 15 := by decide +kernel
theorem stay_43_16 : fast43.test 16 := by decide +kernel
theorem stay_43_17 : fast43.test 17 := by decide +kernel
theorem stay_43_18 : fast43.test 18 := by decide +kernel
theorem stay_43_19 : fast43.test 19 := by decide +kernel
theorem stay_43_20 : fast43.test 20 := by decide +kernel
theorem stay_43_21 : fast43.test 21 := by decide +kernel

theorem checked43 : Certified caps43 := by
  refine ⟨lines43,idle43,vectors43,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps43.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_43_8,tag_43_9,tag_43_10,tag_43_11,tag_43_12,tag_43_13,tag_43_14,
      tag_43_15,tag_43_16,tag_43_17,tag_43_18,tag_43_19,tag_43_20,tag_43_21,by simp⟩
  · apply checkStay table43
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast43.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_43_8,stay_43_9,stay_43_10,stay_43_11,stay_43_12,stay_43_13,stay_43_14,
      stay_43_15,stay_43_16,stay_43_17,stay_43_18,stay_43_19,stay_43_20,stay_43_21,by simp⟩

#print axioms checked43
end Erdos151.Cap21.Limit.StepThree
