import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle92 : plan92.idleLine := by decide +kernel
theorem lines92 : caps92.side := by decide +kernel
theorem vectors92 : plan92.vectors := by decide +kernel
theorem table92 : fast92.checked := by decide +kernel

theorem tag_92_8 : caps92.tagTest 8 := by decide +kernel
theorem tag_92_9 : caps92.tagTest 9 := by decide +kernel
theorem tag_92_10 : caps92.tagTest 10 := by decide +kernel
theorem tag_92_11 : caps92.tagTest 11 := by decide +kernel
theorem tag_92_12 : caps92.tagTest 12 := by decide +kernel
theorem tag_92_13 : caps92.tagTest 13 := by decide +kernel
theorem tag_92_14 : caps92.tagTest 14 := by decide +kernel
theorem tag_92_15 : caps92.tagTest 15 := by decide +kernel
theorem tag_92_16 : caps92.tagTest 16 := by decide +kernel
theorem tag_92_17 : caps92.tagTest 17 := by decide +kernel
theorem tag_92_18 : caps92.tagTest 18 := by decide +kernel
theorem tag_92_19 : caps92.tagTest 19 := by decide +kernel
theorem tag_92_20 : caps92.tagTest 20 := by decide +kernel
theorem tag_92_21 : caps92.tagTest 21 := by decide +kernel
theorem stay_92_8 : fast92.test 8 := by decide +kernel
theorem stay_92_9 : fast92.test 9 := by decide +kernel
theorem stay_92_10 : fast92.test 10 := by decide +kernel
theorem stay_92_11 : fast92.test 11 := by decide +kernel
theorem stay_92_12 : fast92.test 12 := by decide +kernel
theorem stay_92_13 : fast92.test 13 := by decide +kernel
theorem stay_92_14 : fast92.test 14 := by decide +kernel
theorem stay_92_15 : fast92.test 15 := by decide +kernel
theorem stay_92_16 : fast92.test 16 := by decide +kernel
theorem stay_92_17 : fast92.test 17 := by decide +kernel
theorem stay_92_18 : fast92.test 18 := by decide +kernel
theorem stay_92_19 : fast92.test 19 := by decide +kernel
theorem stay_92_20 : fast92.test 20 := by decide +kernel
theorem stay_92_21 : fast92.test 21 := by decide +kernel

theorem checked92 : Certified caps92 := by
  refine ⟨lines92,idle92,vectors92,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps92.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_92_8,tag_92_9,tag_92_10,tag_92_11,tag_92_12,tag_92_13,tag_92_14,
      tag_92_15,tag_92_16,tag_92_17,tag_92_18,tag_92_19,tag_92_20,tag_92_21,by simp⟩
  · apply checkStay table92
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast92.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_92_8,stay_92_9,stay_92_10,stay_92_11,stay_92_12,stay_92_13,stay_92_14,
      stay_92_15,stay_92_16,stay_92_17,stay_92_18,stay_92_19,stay_92_20,stay_92_21,by simp⟩

#print axioms checked92
end Erdos151.Cap21.Limit.StepFour
