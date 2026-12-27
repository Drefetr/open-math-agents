import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle15 : plan15.idleLine := by decide +kernel
theorem lines15 : caps15.side := by decide +kernel
theorem vectors15 : plan15.vectors := by decide +kernel
theorem table15 : fast15.checked := by decide +kernel

theorem tag_15_8 : caps15.tagTest 8 := by decide +kernel
theorem tag_15_9 : caps15.tagTest 9 := by decide +kernel
theorem tag_15_10 : caps15.tagTest 10 := by decide +kernel
theorem tag_15_11 : caps15.tagTest 11 := by decide +kernel
theorem tag_15_12 : caps15.tagTest 12 := by decide +kernel
theorem tag_15_13 : caps15.tagTest 13 := by decide +kernel
theorem tag_15_14 : caps15.tagTest 14 := by decide +kernel
theorem tag_15_15 : caps15.tagTest 15 := by decide +kernel
theorem tag_15_16 : caps15.tagTest 16 := by decide +kernel
theorem tag_15_17 : caps15.tagTest 17 := by decide +kernel
theorem tag_15_18 : caps15.tagTest 18 := by decide +kernel
theorem tag_15_19 : caps15.tagTest 19 := by decide +kernel
theorem tag_15_20 : caps15.tagTest 20 := by decide +kernel
theorem tag_15_21 : caps15.tagTest 21 := by decide +kernel
theorem stay_15_8 : fast15.test 8 := by decide +kernel
theorem stay_15_9 : fast15.test 9 := by decide +kernel
theorem stay_15_10 : fast15.test 10 := by decide +kernel
theorem stay_15_11 : fast15.test 11 := by decide +kernel
theorem stay_15_12 : fast15.test 12 := by decide +kernel
theorem stay_15_13 : fast15.test 13 := by decide +kernel
theorem stay_15_14 : fast15.test 14 := by decide +kernel
theorem stay_15_15 : fast15.test 15 := by decide +kernel
theorem stay_15_16 : fast15.test 16 := by decide +kernel
theorem stay_15_17 : fast15.test 17 := by decide +kernel
theorem stay_15_18 : fast15.test 18 := by decide +kernel
theorem stay_15_19 : fast15.test 19 := by decide +kernel
theorem stay_15_20 : fast15.test 20 := by decide +kernel
theorem stay_15_21 : fast15.test 21 := by decide +kernel

theorem checked15 : Certified caps15 := by
  refine ⟨lines15,idle15,vectors15,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps15.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_15_8,tag_15_9,tag_15_10,tag_15_11,tag_15_12,tag_15_13,tag_15_14,
      tag_15_15,tag_15_16,tag_15_17,tag_15_18,tag_15_19,tag_15_20,tag_15_21,by simp⟩
  · apply checkStay table15
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast15.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_15_8,stay_15_9,stay_15_10,stay_15_11,stay_15_12,stay_15_13,stay_15_14,
      stay_15_15,stay_15_16,stay_15_17,stay_15_18,stay_15_19,stay_15_20,stay_15_21,by simp⟩

#print axioms checked15
end Erdos151.Cap21.Limit.StepThree
