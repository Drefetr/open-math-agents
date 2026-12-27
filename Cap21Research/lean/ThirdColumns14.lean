import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle14 : plan14.idleLine := by decide +kernel
theorem lines14 : caps14.side := by decide +kernel
theorem vectors14 : plan14.vectors := by decide +kernel
theorem table14 : fast14.checked := by decide +kernel

theorem tag_14_8 : caps14.tagTest 8 := by decide +kernel
theorem tag_14_9 : caps14.tagTest 9 := by decide +kernel
theorem tag_14_10 : caps14.tagTest 10 := by decide +kernel
theorem tag_14_11 : caps14.tagTest 11 := by decide +kernel
theorem tag_14_12 : caps14.tagTest 12 := by decide +kernel
theorem tag_14_13 : caps14.tagTest 13 := by decide +kernel
theorem tag_14_14 : caps14.tagTest 14 := by decide +kernel
theorem tag_14_15 : caps14.tagTest 15 := by decide +kernel
theorem tag_14_16 : caps14.tagTest 16 := by decide +kernel
theorem tag_14_17 : caps14.tagTest 17 := by decide +kernel
theorem tag_14_18 : caps14.tagTest 18 := by decide +kernel
theorem tag_14_19 : caps14.tagTest 19 := by decide +kernel
theorem tag_14_20 : caps14.tagTest 20 := by decide +kernel
theorem tag_14_21 : caps14.tagTest 21 := by decide +kernel
theorem stay_14_8 : fast14.test 8 := by decide +kernel
theorem stay_14_9 : fast14.test 9 := by decide +kernel
theorem stay_14_10 : fast14.test 10 := by decide +kernel
theorem stay_14_11 : fast14.test 11 := by decide +kernel
theorem stay_14_12 : fast14.test 12 := by decide +kernel
theorem stay_14_13 : fast14.test 13 := by decide +kernel
theorem stay_14_14 : fast14.test 14 := by decide +kernel
theorem stay_14_15 : fast14.test 15 := by decide +kernel
theorem stay_14_16 : fast14.test 16 := by decide +kernel
theorem stay_14_17 : fast14.test 17 := by decide +kernel
theorem stay_14_18 : fast14.test 18 := by decide +kernel
theorem stay_14_19 : fast14.test 19 := by decide +kernel
theorem stay_14_20 : fast14.test 20 := by decide +kernel
theorem stay_14_21 : fast14.test 21 := by decide +kernel

theorem checked14 : Certified caps14 := by
  refine ⟨lines14,idle14,vectors14,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps14.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_14_8,tag_14_9,tag_14_10,tag_14_11,tag_14_12,tag_14_13,tag_14_14,
      tag_14_15,tag_14_16,tag_14_17,tag_14_18,tag_14_19,tag_14_20,tag_14_21,by simp⟩
  · apply checkStay table14
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast14.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_14_8,stay_14_9,stay_14_10,stay_14_11,stay_14_12,stay_14_13,stay_14_14,
      stay_14_15,stay_14_16,stay_14_17,stay_14_18,stay_14_19,stay_14_20,stay_14_21,by simp⟩

#print axioms checked14
end Erdos151.Cap21.Limit.StepThree
