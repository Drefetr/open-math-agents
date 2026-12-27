import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle49 : plan49.idleLine := by decide +kernel
theorem lines49 : caps49.side := by decide +kernel
theorem vectors49 : plan49.vectors := by decide +kernel
theorem table49 : fast49.checked := by decide +kernel

theorem tag_49_8 : caps49.tagTest 8 := by decide +kernel
theorem tag_49_9 : caps49.tagTest 9 := by decide +kernel
theorem tag_49_10 : caps49.tagTest 10 := by decide +kernel
theorem tag_49_11 : caps49.tagTest 11 := by decide +kernel
theorem tag_49_12 : caps49.tagTest 12 := by decide +kernel
theorem tag_49_13 : caps49.tagTest 13 := by decide +kernel
theorem tag_49_14 : caps49.tagTest 14 := by decide +kernel
theorem tag_49_15 : caps49.tagTest 15 := by decide +kernel
theorem tag_49_16 : caps49.tagTest 16 := by decide +kernel
theorem tag_49_17 : caps49.tagTest 17 := by decide +kernel
theorem tag_49_18 : caps49.tagTest 18 := by decide +kernel
theorem tag_49_19 : caps49.tagTest 19 := by decide +kernel
theorem tag_49_20 : caps49.tagTest 20 := by decide +kernel
theorem tag_49_21 : caps49.tagTest 21 := by decide +kernel
theorem stay_49_8 : fast49.test 8 := by decide +kernel
theorem stay_49_9 : fast49.test 9 := by decide +kernel
theorem stay_49_10 : fast49.test 10 := by decide +kernel
theorem stay_49_11 : fast49.test 11 := by decide +kernel
theorem stay_49_12 : fast49.test 12 := by decide +kernel
theorem stay_49_13 : fast49.test 13 := by decide +kernel
theorem stay_49_14 : fast49.test 14 := by decide +kernel
theorem stay_49_15 : fast49.test 15 := by decide +kernel
theorem stay_49_16 : fast49.test 16 := by decide +kernel
theorem stay_49_17 : fast49.test 17 := by decide +kernel
theorem stay_49_18 : fast49.test 18 := by decide +kernel
theorem stay_49_19 : fast49.test 19 := by decide +kernel
theorem stay_49_20 : fast49.test 20 := by decide +kernel
theorem stay_49_21 : fast49.test 21 := by decide +kernel

theorem checked49 : Certified caps49 := by
  refine ⟨lines49,idle49,vectors49,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps49.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_49_8,tag_49_9,tag_49_10,tag_49_11,tag_49_12,tag_49_13,tag_49_14,
      tag_49_15,tag_49_16,tag_49_17,tag_49_18,tag_49_19,tag_49_20,tag_49_21,by simp⟩
  · apply checkStay table49
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast49.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_49_8,stay_49_9,stay_49_10,stay_49_11,stay_49_12,stay_49_13,stay_49_14,
      stay_49_15,stay_49_16,stay_49_17,stay_49_18,stay_49_19,stay_49_20,stay_49_21,by simp⟩

#print axioms checked49
end Erdos151.Cap21.Limit.StepThree
