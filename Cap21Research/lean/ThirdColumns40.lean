import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle40 : plan40.idleLine := by decide +kernel
theorem lines40 : caps40.side := by decide +kernel
theorem vectors40 : plan40.vectors := by decide +kernel
theorem table40 : fast40.checked := by decide +kernel

theorem tag_40_8 : caps40.tagTest 8 := by decide +kernel
theorem tag_40_9 : caps40.tagTest 9 := by decide +kernel
theorem tag_40_10 : caps40.tagTest 10 := by decide +kernel
theorem tag_40_11 : caps40.tagTest 11 := by decide +kernel
theorem tag_40_12 : caps40.tagTest 12 := by decide +kernel
theorem tag_40_13 : caps40.tagTest 13 := by decide +kernel
theorem tag_40_14 : caps40.tagTest 14 := by decide +kernel
theorem tag_40_15 : caps40.tagTest 15 := by decide +kernel
theorem tag_40_16 : caps40.tagTest 16 := by decide +kernel
theorem tag_40_17 : caps40.tagTest 17 := by decide +kernel
theorem tag_40_18 : caps40.tagTest 18 := by decide +kernel
theorem tag_40_19 : caps40.tagTest 19 := by decide +kernel
theorem tag_40_20 : caps40.tagTest 20 := by decide +kernel
theorem tag_40_21 : caps40.tagTest 21 := by decide +kernel
theorem stay_40_8 : fast40.test 8 := by decide +kernel
theorem stay_40_9 : fast40.test 9 := by decide +kernel
theorem stay_40_10 : fast40.test 10 := by decide +kernel
theorem stay_40_11 : fast40.test 11 := by decide +kernel
theorem stay_40_12 : fast40.test 12 := by decide +kernel
theorem stay_40_13 : fast40.test 13 := by decide +kernel
theorem stay_40_14 : fast40.test 14 := by decide +kernel
theorem stay_40_15 : fast40.test 15 := by decide +kernel
theorem stay_40_16 : fast40.test 16 := by decide +kernel
theorem stay_40_17 : fast40.test 17 := by decide +kernel
theorem stay_40_18 : fast40.test 18 := by decide +kernel
theorem stay_40_19 : fast40.test 19 := by decide +kernel
theorem stay_40_20 : fast40.test 20 := by decide +kernel
theorem stay_40_21 : fast40.test 21 := by decide +kernel

theorem checked40 : Certified caps40 := by
  refine ⟨lines40,idle40,vectors40,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps40.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_40_8,tag_40_9,tag_40_10,tag_40_11,tag_40_12,tag_40_13,tag_40_14,
      tag_40_15,tag_40_16,tag_40_17,tag_40_18,tag_40_19,tag_40_20,tag_40_21,by simp⟩
  · apply checkStay table40
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast40.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_40_8,stay_40_9,stay_40_10,stay_40_11,stay_40_12,stay_40_13,stay_40_14,
      stay_40_15,stay_40_16,stay_40_17,stay_40_18,stay_40_19,stay_40_20,stay_40_21,by simp⟩

#print axioms checked40
end Erdos151.Cap21.Limit.StepThree
