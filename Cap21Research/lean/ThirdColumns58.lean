import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle58 : plan58.idleLine := by decide +kernel
theorem lines58 : caps58.side := by decide +kernel
theorem vectors58 : plan58.vectors := by decide +kernel
theorem table58 : fast58.checked := by decide +kernel

theorem tag_58_8 : caps58.tagTest 8 := by decide +kernel
theorem tag_58_9 : caps58.tagTest 9 := by decide +kernel
theorem tag_58_10 : caps58.tagTest 10 := by decide +kernel
theorem tag_58_11 : caps58.tagTest 11 := by decide +kernel
theorem tag_58_12 : caps58.tagTest 12 := by decide +kernel
theorem tag_58_13 : caps58.tagTest 13 := by decide +kernel
theorem tag_58_14 : caps58.tagTest 14 := by decide +kernel
theorem tag_58_15 : caps58.tagTest 15 := by decide +kernel
theorem tag_58_16 : caps58.tagTest 16 := by decide +kernel
theorem tag_58_17 : caps58.tagTest 17 := by decide +kernel
theorem tag_58_18 : caps58.tagTest 18 := by decide +kernel
theorem tag_58_19 : caps58.tagTest 19 := by decide +kernel
theorem tag_58_20 : caps58.tagTest 20 := by decide +kernel
theorem tag_58_21 : caps58.tagTest 21 := by decide +kernel
theorem stay_58_8 : fast58.test 8 := by decide +kernel
theorem stay_58_9 : fast58.test 9 := by decide +kernel
theorem stay_58_10 : fast58.test 10 := by decide +kernel
theorem stay_58_11 : fast58.test 11 := by decide +kernel
theorem stay_58_12 : fast58.test 12 := by decide +kernel
theorem stay_58_13 : fast58.test 13 := by decide +kernel
theorem stay_58_14 : fast58.test 14 := by decide +kernel
theorem stay_58_15 : fast58.test 15 := by decide +kernel
theorem stay_58_16 : fast58.test 16 := by decide +kernel
theorem stay_58_17 : fast58.test 17 := by decide +kernel
theorem stay_58_18 : fast58.test 18 := by decide +kernel
theorem stay_58_19 : fast58.test 19 := by decide +kernel
theorem stay_58_20 : fast58.test 20 := by decide +kernel
theorem stay_58_21 : fast58.test 21 := by decide +kernel

theorem checked58 : Certified caps58 := by
  refine ⟨lines58,idle58,vectors58,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps58.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_58_8,tag_58_9,tag_58_10,tag_58_11,tag_58_12,tag_58_13,tag_58_14,
      tag_58_15,tag_58_16,tag_58_17,tag_58_18,tag_58_19,tag_58_20,tag_58_21,by simp⟩
  · apply checkStay table58
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast58.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_58_8,stay_58_9,stay_58_10,stay_58_11,stay_58_12,stay_58_13,stay_58_14,
      stay_58_15,stay_58_16,stay_58_17,stay_58_18,stay_58_19,stay_58_20,stay_58_21,by simp⟩

#print axioms checked58
end Erdos151.Cap21.Limit.StepThree
