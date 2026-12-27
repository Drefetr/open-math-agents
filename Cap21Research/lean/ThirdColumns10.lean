import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle10 : plan10.idleLine := by decide +kernel
theorem lines10 : caps10.side := by decide +kernel
theorem vectors10 : plan10.vectors := by decide +kernel
theorem table10 : fast10.checked := by decide +kernel

theorem tag_10_8 : caps10.tagTest 8 := by decide +kernel
theorem tag_10_9 : caps10.tagTest 9 := by decide +kernel
theorem tag_10_10 : caps10.tagTest 10 := by decide +kernel
theorem tag_10_11 : caps10.tagTest 11 := by decide +kernel
theorem tag_10_12 : caps10.tagTest 12 := by decide +kernel
theorem tag_10_13 : caps10.tagTest 13 := by decide +kernel
theorem tag_10_14 : caps10.tagTest 14 := by decide +kernel
theorem tag_10_15 : caps10.tagTest 15 := by decide +kernel
theorem tag_10_16 : caps10.tagTest 16 := by decide +kernel
theorem tag_10_17 : caps10.tagTest 17 := by decide +kernel
theorem tag_10_18 : caps10.tagTest 18 := by decide +kernel
theorem tag_10_19 : caps10.tagTest 19 := by decide +kernel
theorem tag_10_20 : caps10.tagTest 20 := by decide +kernel
theorem tag_10_21 : caps10.tagTest 21 := by decide +kernel
theorem stay_10_8 : fast10.test 8 := by decide +kernel
theorem stay_10_9 : fast10.test 9 := by decide +kernel
theorem stay_10_10 : fast10.test 10 := by decide +kernel
theorem stay_10_11 : fast10.test 11 := by decide +kernel
theorem stay_10_12 : fast10.test 12 := by decide +kernel
theorem stay_10_13 : fast10.test 13 := by decide +kernel
theorem stay_10_14 : fast10.test 14 := by decide +kernel
theorem stay_10_15 : fast10.test 15 := by decide +kernel
theorem stay_10_16 : fast10.test 16 := by decide +kernel
theorem stay_10_17 : fast10.test 17 := by decide +kernel
theorem stay_10_18 : fast10.test 18 := by decide +kernel
theorem stay_10_19 : fast10.test 19 := by decide +kernel
theorem stay_10_20 : fast10.test 20 := by decide +kernel
theorem stay_10_21 : fast10.test 21 := by decide +kernel

theorem checked10 : Certified caps10 := by
  refine ⟨lines10,idle10,vectors10,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps10.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_10_8,tag_10_9,tag_10_10,tag_10_11,tag_10_12,tag_10_13,tag_10_14,
      tag_10_15,tag_10_16,tag_10_17,tag_10_18,tag_10_19,tag_10_20,tag_10_21,by simp⟩
  · apply checkStay table10
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast10.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_10_8,stay_10_9,stay_10_10,stay_10_11,stay_10_12,stay_10_13,stay_10_14,
      stay_10_15,stay_10_16,stay_10_17,stay_10_18,stay_10_19,stay_10_20,stay_10_21,by simp⟩

#print axioms checked10
end Erdos151.Cap21.Limit.StepThree
