import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle47 : plan47.idleLine := by decide +kernel
theorem lines47 : caps47.side := by decide +kernel
theorem vectors47 : plan47.vectors := by decide +kernel
theorem table47 : fast47.checked := by decide +kernel

theorem tag_47_8 : caps47.tagTest 8 := by decide +kernel
theorem tag_47_9 : caps47.tagTest 9 := by decide +kernel
theorem tag_47_10 : caps47.tagTest 10 := by decide +kernel
theorem tag_47_11 : caps47.tagTest 11 := by decide +kernel
theorem tag_47_12 : caps47.tagTest 12 := by decide +kernel
theorem tag_47_13 : caps47.tagTest 13 := by decide +kernel
theorem tag_47_14 : caps47.tagTest 14 := by decide +kernel
theorem tag_47_15 : caps47.tagTest 15 := by decide +kernel
theorem tag_47_16 : caps47.tagTest 16 := by decide +kernel
theorem tag_47_17 : caps47.tagTest 17 := by decide +kernel
theorem tag_47_18 : caps47.tagTest 18 := by decide +kernel
theorem tag_47_19 : caps47.tagTest 19 := by decide +kernel
theorem tag_47_20 : caps47.tagTest 20 := by decide +kernel
theorem tag_47_21 : caps47.tagTest 21 := by decide +kernel
theorem stay_47_8 : fast47.test 8 := by decide +kernel
theorem stay_47_9 : fast47.test 9 := by decide +kernel
theorem stay_47_10 : fast47.test 10 := by decide +kernel
theorem stay_47_11 : fast47.test 11 := by decide +kernel
theorem stay_47_12 : fast47.test 12 := by decide +kernel
theorem stay_47_13 : fast47.test 13 := by decide +kernel
theorem stay_47_14 : fast47.test 14 := by decide +kernel
theorem stay_47_15 : fast47.test 15 := by decide +kernel
theorem stay_47_16 : fast47.test 16 := by decide +kernel
theorem stay_47_17 : fast47.test 17 := by decide +kernel
theorem stay_47_18 : fast47.test 18 := by decide +kernel
theorem stay_47_19 : fast47.test 19 := by decide +kernel
theorem stay_47_20 : fast47.test 20 := by decide +kernel
theorem stay_47_21 : fast47.test 21 := by decide +kernel

theorem checked47 : Certified caps47 := by
  refine ⟨lines47,idle47,vectors47,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps47.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_47_8,tag_47_9,tag_47_10,tag_47_11,tag_47_12,tag_47_13,tag_47_14,
      tag_47_15,tag_47_16,tag_47_17,tag_47_18,tag_47_19,tag_47_20,tag_47_21,by simp⟩
  · apply checkStay table47
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast47.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_47_8,stay_47_9,stay_47_10,stay_47_11,stay_47_12,stay_47_13,stay_47_14,
      stay_47_15,stay_47_16,stay_47_17,stay_47_18,stay_47_19,stay_47_20,stay_47_21,by simp⟩

#print axioms checked47
end Erdos151.Cap21.Limit.StepThree
