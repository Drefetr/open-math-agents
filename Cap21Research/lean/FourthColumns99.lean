import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle99 : plan99.idleLine := by decide +kernel
theorem lines99 : caps99.side := by decide +kernel
theorem vectors99 : plan99.vectors := by decide +kernel
theorem table99 : fast99.checked := by decide +kernel

theorem tag_99_8 : caps99.tagTest 8 := by decide +kernel
theorem tag_99_9 : caps99.tagTest 9 := by decide +kernel
theorem tag_99_10 : caps99.tagTest 10 := by decide +kernel
theorem tag_99_11 : caps99.tagTest 11 := by decide +kernel
theorem tag_99_12 : caps99.tagTest 12 := by decide +kernel
theorem tag_99_13 : caps99.tagTest 13 := by decide +kernel
theorem tag_99_14 : caps99.tagTest 14 := by decide +kernel
theorem tag_99_15 : caps99.tagTest 15 := by decide +kernel
theorem tag_99_16 : caps99.tagTest 16 := by decide +kernel
theorem tag_99_17 : caps99.tagTest 17 := by decide +kernel
theorem tag_99_18 : caps99.tagTest 18 := by decide +kernel
theorem tag_99_19 : caps99.tagTest 19 := by decide +kernel
theorem tag_99_20 : caps99.tagTest 20 := by decide +kernel
theorem tag_99_21 : caps99.tagTest 21 := by decide +kernel
theorem stay_99_8 : fast99.test 8 := by decide +kernel
theorem stay_99_9 : fast99.test 9 := by decide +kernel
theorem stay_99_10 : fast99.test 10 := by decide +kernel
theorem stay_99_11 : fast99.test 11 := by decide +kernel
theorem stay_99_12 : fast99.test 12 := by decide +kernel
theorem stay_99_13 : fast99.test 13 := by decide +kernel
theorem stay_99_14 : fast99.test 14 := by decide +kernel
theorem stay_99_15 : fast99.test 15 := by decide +kernel
theorem stay_99_16 : fast99.test 16 := by decide +kernel
theorem stay_99_17 : fast99.test 17 := by decide +kernel
theorem stay_99_18 : fast99.test 18 := by decide +kernel
theorem stay_99_19 : fast99.test 19 := by decide +kernel
theorem stay_99_20 : fast99.test 20 := by decide +kernel
theorem stay_99_21 : fast99.test 21 := by decide +kernel

theorem checked99 : Certified caps99 := by
  refine ⟨lines99,idle99,vectors99,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps99.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_99_8,tag_99_9,tag_99_10,tag_99_11,tag_99_12,tag_99_13,tag_99_14,
      tag_99_15,tag_99_16,tag_99_17,tag_99_18,tag_99_19,tag_99_20,tag_99_21,by simp⟩
  · apply checkStay table99
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast99.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_99_8,stay_99_9,stay_99_10,stay_99_11,stay_99_12,stay_99_13,stay_99_14,
      stay_99_15,stay_99_16,stay_99_17,stay_99_18,stay_99_19,stay_99_20,stay_99_21,by simp⟩

#print axioms checked99
end Erdos151.Cap21.Limit.StepFour
