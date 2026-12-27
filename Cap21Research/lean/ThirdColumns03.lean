import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle3 : plan3.idleLine := by decide +kernel
theorem lines3 : caps3.side := by decide +kernel
theorem vectors3 : plan3.vectors := by decide +kernel
theorem table3 : fast3.checked := by decide +kernel

theorem tag_3_8 : caps3.tagTest 8 := by decide +kernel
theorem tag_3_9 : caps3.tagTest 9 := by decide +kernel
theorem tag_3_10 : caps3.tagTest 10 := by decide +kernel
theorem tag_3_11 : caps3.tagTest 11 := by decide +kernel
theorem tag_3_12 : caps3.tagTest 12 := by decide +kernel
theorem tag_3_13 : caps3.tagTest 13 := by decide +kernel
theorem tag_3_14 : caps3.tagTest 14 := by decide +kernel
theorem tag_3_15 : caps3.tagTest 15 := by decide +kernel
theorem tag_3_16 : caps3.tagTest 16 := by decide +kernel
theorem tag_3_17 : caps3.tagTest 17 := by decide +kernel
theorem tag_3_18 : caps3.tagTest 18 := by decide +kernel
theorem tag_3_19 : caps3.tagTest 19 := by decide +kernel
theorem tag_3_20 : caps3.tagTest 20 := by decide +kernel
theorem tag_3_21 : caps3.tagTest 21 := by decide +kernel
theorem stay_3_8 : fast3.test 8 := by decide +kernel
theorem stay_3_9 : fast3.test 9 := by decide +kernel
theorem stay_3_10 : fast3.test 10 := by decide +kernel
theorem stay_3_11 : fast3.test 11 := by decide +kernel
theorem stay_3_12 : fast3.test 12 := by decide +kernel
theorem stay_3_13 : fast3.test 13 := by decide +kernel
theorem stay_3_14 : fast3.test 14 := by decide +kernel
theorem stay_3_15 : fast3.test 15 := by decide +kernel
theorem stay_3_16 : fast3.test 16 := by decide +kernel
theorem stay_3_17 : fast3.test 17 := by decide +kernel
theorem stay_3_18 : fast3.test 18 := by decide +kernel
theorem stay_3_19 : fast3.test 19 := by decide +kernel
theorem stay_3_20 : fast3.test 20 := by decide +kernel
theorem stay_3_21 : fast3.test 21 := by decide +kernel

theorem checked3 : Certified caps3 := by
  refine ⟨lines3,idle3,vectors3,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps3.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_3_8,tag_3_9,tag_3_10,tag_3_11,tag_3_12,tag_3_13,tag_3_14,
      tag_3_15,tag_3_16,tag_3_17,tag_3_18,tag_3_19,tag_3_20,tag_3_21,by simp⟩
  · apply checkStay table3
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast3.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_3_8,stay_3_9,stay_3_10,stay_3_11,stay_3_12,stay_3_13,stay_3_14,
      stay_3_15,stay_3_16,stay_3_17,stay_3_18,stay_3_19,stay_3_20,stay_3_21,by simp⟩

#print axioms checked3
end Erdos151.Cap21.Limit.StepThree
