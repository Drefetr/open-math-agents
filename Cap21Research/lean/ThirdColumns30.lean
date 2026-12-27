import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle30 : plan30.idleLine := by decide +kernel
theorem lines30 : caps30.side := by decide +kernel
theorem vectors30 : plan30.vectors := by decide +kernel
theorem table30 : fast30.checked := by decide +kernel

theorem tag_30_8 : caps30.tagTest 8 := by decide +kernel
theorem tag_30_9 : caps30.tagTest 9 := by decide +kernel
theorem tag_30_10 : caps30.tagTest 10 := by decide +kernel
theorem tag_30_11 : caps30.tagTest 11 := by decide +kernel
theorem tag_30_12 : caps30.tagTest 12 := by decide +kernel
theorem tag_30_13 : caps30.tagTest 13 := by decide +kernel
theorem tag_30_14 : caps30.tagTest 14 := by decide +kernel
theorem tag_30_15 : caps30.tagTest 15 := by decide +kernel
theorem tag_30_16 : caps30.tagTest 16 := by decide +kernel
theorem tag_30_17 : caps30.tagTest 17 := by decide +kernel
theorem tag_30_18 : caps30.tagTest 18 := by decide +kernel
theorem tag_30_19 : caps30.tagTest 19 := by decide +kernel
theorem tag_30_20 : caps30.tagTest 20 := by decide +kernel
theorem tag_30_21 : caps30.tagTest 21 := by decide +kernel
theorem stay_30_8 : fast30.test 8 := by decide +kernel
theorem stay_30_9 : fast30.test 9 := by decide +kernel
theorem stay_30_10 : fast30.test 10 := by decide +kernel
theorem stay_30_11 : fast30.test 11 := by decide +kernel
theorem stay_30_12 : fast30.test 12 := by decide +kernel
theorem stay_30_13 : fast30.test 13 := by decide +kernel
theorem stay_30_14 : fast30.test 14 := by decide +kernel
theorem stay_30_15 : fast30.test 15 := by decide +kernel
theorem stay_30_16 : fast30.test 16 := by decide +kernel
theorem stay_30_17 : fast30.test 17 := by decide +kernel
theorem stay_30_18 : fast30.test 18 := by decide +kernel
theorem stay_30_19 : fast30.test 19 := by decide +kernel
theorem stay_30_20 : fast30.test 20 := by decide +kernel
theorem stay_30_21 : fast30.test 21 := by decide +kernel

theorem checked30 : Certified caps30 := by
  refine ⟨lines30,idle30,vectors30,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps30.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_30_8,tag_30_9,tag_30_10,tag_30_11,tag_30_12,tag_30_13,tag_30_14,
      tag_30_15,tag_30_16,tag_30_17,tag_30_18,tag_30_19,tag_30_20,tag_30_21,by simp⟩
  · apply checkStay table30
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast30.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_30_8,stay_30_9,stay_30_10,stay_30_11,stay_30_12,stay_30_13,stay_30_14,
      stay_30_15,stay_30_16,stay_30_17,stay_30_18,stay_30_19,stay_30_20,stay_30_21,by simp⟩

#print axioms checked30
end Erdos151.Cap21.Limit.StepThree
