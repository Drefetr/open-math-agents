import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle44 : plan44.idleLine := by decide +kernel
theorem lines44 : caps44.side := by decide +kernel
theorem vectors44 : plan44.vectors := by decide +kernel
theorem table44 : fast44.checked := by decide +kernel

theorem tag_44_8 : caps44.tagTest 8 := by decide +kernel
theorem tag_44_9 : caps44.tagTest 9 := by decide +kernel
theorem tag_44_10 : caps44.tagTest 10 := by decide +kernel
theorem tag_44_11 : caps44.tagTest 11 := by decide +kernel
theorem tag_44_12 : caps44.tagTest 12 := by decide +kernel
theorem tag_44_13 : caps44.tagTest 13 := by decide +kernel
theorem tag_44_14 : caps44.tagTest 14 := by decide +kernel
theorem tag_44_15 : caps44.tagTest 15 := by decide +kernel
theorem tag_44_16 : caps44.tagTest 16 := by decide +kernel
theorem tag_44_17 : caps44.tagTest 17 := by decide +kernel
theorem tag_44_18 : caps44.tagTest 18 := by decide +kernel
theorem tag_44_19 : caps44.tagTest 19 := by decide +kernel
theorem tag_44_20 : caps44.tagTest 20 := by decide +kernel
theorem tag_44_21 : caps44.tagTest 21 := by decide +kernel
theorem stay_44_8 : fast44.test 8 := by decide +kernel
theorem stay_44_9 : fast44.test 9 := by decide +kernel
theorem stay_44_10 : fast44.test 10 := by decide +kernel
theorem stay_44_11 : fast44.test 11 := by decide +kernel
theorem stay_44_12 : fast44.test 12 := by decide +kernel
theorem stay_44_13 : fast44.test 13 := by decide +kernel
theorem stay_44_14 : fast44.test 14 := by decide +kernel
theorem stay_44_15 : fast44.test 15 := by decide +kernel
theorem stay_44_16 : fast44.test 16 := by decide +kernel
theorem stay_44_17 : fast44.test 17 := by decide +kernel
theorem stay_44_18 : fast44.test 18 := by decide +kernel
theorem stay_44_19 : fast44.test 19 := by decide +kernel
theorem stay_44_20 : fast44.test 20 := by decide +kernel
theorem stay_44_21 : fast44.test 21 := by decide +kernel

theorem checked44 : Certified caps44 := by
  refine ⟨lines44,idle44,vectors44,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps44.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_44_8,tag_44_9,tag_44_10,tag_44_11,tag_44_12,tag_44_13,tag_44_14,
      tag_44_15,tag_44_16,tag_44_17,tag_44_18,tag_44_19,tag_44_20,tag_44_21,by simp⟩
  · apply checkStay table44
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast44.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_44_8,stay_44_9,stay_44_10,stay_44_11,stay_44_12,stay_44_13,stay_44_14,
      stay_44_15,stay_44_16,stay_44_17,stay_44_18,stay_44_19,stay_44_20,stay_44_21,by simp⟩

#print axioms checked44
end Erdos151.Cap21.Limit.StepThree
