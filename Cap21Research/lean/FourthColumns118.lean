import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle118 : plan118.idleLine := by decide +kernel
theorem lines118 : caps118.side := by decide +kernel
theorem vectors118 : plan118.vectors := by decide +kernel
theorem table118 : fast118.checked := by decide +kernel

theorem tag_118_8 : caps118.tagTest 8 := by decide +kernel
theorem tag_118_9 : caps118.tagTest 9 := by decide +kernel
theorem tag_118_10 : caps118.tagTest 10 := by decide +kernel
theorem tag_118_11 : caps118.tagTest 11 := by decide +kernel
theorem tag_118_12 : caps118.tagTest 12 := by decide +kernel
theorem tag_118_13 : caps118.tagTest 13 := by decide +kernel
theorem tag_118_14 : caps118.tagTest 14 := by decide +kernel
theorem tag_118_15 : caps118.tagTest 15 := by decide +kernel
theorem tag_118_16 : caps118.tagTest 16 := by decide +kernel
theorem tag_118_17 : caps118.tagTest 17 := by decide +kernel
theorem tag_118_18 : caps118.tagTest 18 := by decide +kernel
theorem tag_118_19 : caps118.tagTest 19 := by decide +kernel
theorem tag_118_20 : caps118.tagTest 20 := by decide +kernel
theorem tag_118_21 : caps118.tagTest 21 := by decide +kernel
theorem stay_118_8 : fast118.test 8 := by decide +kernel
theorem stay_118_9 : fast118.test 9 := by decide +kernel
theorem stay_118_10 : fast118.test 10 := by decide +kernel
theorem stay_118_11 : fast118.test 11 := by decide +kernel
theorem stay_118_12 : fast118.test 12 := by decide +kernel
theorem stay_118_13 : fast118.test 13 := by decide +kernel
theorem stay_118_14 : fast118.test 14 := by decide +kernel
theorem stay_118_15 : fast118.test 15 := by decide +kernel
theorem stay_118_16 : fast118.test 16 := by decide +kernel
theorem stay_118_17 : fast118.test 17 := by decide +kernel
theorem stay_118_18 : fast118.test 18 := by decide +kernel
theorem stay_118_19 : fast118.test 19 := by decide +kernel
theorem stay_118_20 : fast118.test 20 := by decide +kernel
theorem stay_118_21 : fast118.test 21 := by decide +kernel

theorem checked118 : Certified caps118 := by
  refine ⟨lines118,idle118,vectors118,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps118.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_118_8,tag_118_9,tag_118_10,tag_118_11,tag_118_12,tag_118_13,tag_118_14,
      tag_118_15,tag_118_16,tag_118_17,tag_118_18,tag_118_19,tag_118_20,tag_118_21,by simp⟩
  · apply checkStay table118
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast118.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_118_8,stay_118_9,stay_118_10,stay_118_11,stay_118_12,stay_118_13,stay_118_14,
      stay_118_15,stay_118_16,stay_118_17,stay_118_18,stay_118_19,stay_118_20,stay_118_21,by simp⟩

#print axioms checked118
end Erdos151.Cap21.Limit.StepFour
