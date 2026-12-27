import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle6 : plan6.idleLine := by decide +kernel
theorem lines6 : caps6.side := by decide +kernel
theorem vectors6 : plan6.vectors := by decide +kernel
theorem table6 : fast6.checked := by decide +kernel

theorem tag_6_8 : caps6.tagTest 8 := by decide +kernel
theorem tag_6_9 : caps6.tagTest 9 := by decide +kernel
theorem tag_6_10 : caps6.tagTest 10 := by decide +kernel
theorem tag_6_11 : caps6.tagTest 11 := by decide +kernel
theorem tag_6_12 : caps6.tagTest 12 := by decide +kernel
theorem tag_6_13 : caps6.tagTest 13 := by decide +kernel
theorem tag_6_14 : caps6.tagTest 14 := by decide +kernel
theorem tag_6_15 : caps6.tagTest 15 := by decide +kernel
theorem tag_6_16 : caps6.tagTest 16 := by decide +kernel
theorem tag_6_17 : caps6.tagTest 17 := by decide +kernel
theorem tag_6_18 : caps6.tagTest 18 := by decide +kernel
theorem tag_6_19 : caps6.tagTest 19 := by decide +kernel
theorem tag_6_20 : caps6.tagTest 20 := by decide +kernel
theorem tag_6_21 : caps6.tagTest 21 := by decide +kernel
theorem stay_6_8 : fast6.test 8 := by decide +kernel
theorem stay_6_9 : fast6.test 9 := by decide +kernel
theorem stay_6_10 : fast6.test 10 := by decide +kernel
theorem stay_6_11 : fast6.test 11 := by decide +kernel
theorem stay_6_12 : fast6.test 12 := by decide +kernel
theorem stay_6_13 : fast6.test 13 := by decide +kernel
theorem stay_6_14 : fast6.test 14 := by decide +kernel
theorem stay_6_15 : fast6.test 15 := by decide +kernel
theorem stay_6_16 : fast6.test 16 := by decide +kernel
theorem stay_6_17 : fast6.test 17 := by decide +kernel
theorem stay_6_18 : fast6.test 18 := by decide +kernel
theorem stay_6_19 : fast6.test 19 := by decide +kernel
theorem stay_6_20 : fast6.test 20 := by decide +kernel
theorem stay_6_21 : fast6.test 21 := by decide +kernel

theorem checked6 : Certified caps6 := by
  refine ⟨lines6,idle6,vectors6,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps6.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_6_8,tag_6_9,tag_6_10,tag_6_11,tag_6_12,tag_6_13,tag_6_14,
      tag_6_15,tag_6_16,tag_6_17,tag_6_18,tag_6_19,tag_6_20,tag_6_21,by simp⟩
  · apply checkStay table6
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast6.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_6_8,stay_6_9,stay_6_10,stay_6_11,stay_6_12,stay_6_13,stay_6_14,
      stay_6_15,stay_6_16,stay_6_17,stay_6_18,stay_6_19,stay_6_20,stay_6_21,by simp⟩

#print axioms checked6
end Erdos151.Cap21.Limit.StepThree
