import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle9 : plan9.idleLine := by decide +kernel
theorem lines9 : caps9.side := by decide +kernel
theorem vectors9 : plan9.vectors := by decide +kernel
theorem table9 : fast9.checked := by decide +kernel

theorem tag_9_8 : caps9.tagTest 8 := by decide +kernel
theorem tag_9_9 : caps9.tagTest 9 := by decide +kernel
theorem tag_9_10 : caps9.tagTest 10 := by decide +kernel
theorem tag_9_11 : caps9.tagTest 11 := by decide +kernel
theorem tag_9_12 : caps9.tagTest 12 := by decide +kernel
theorem tag_9_13 : caps9.tagTest 13 := by decide +kernel
theorem tag_9_14 : caps9.tagTest 14 := by decide +kernel
theorem tag_9_15 : caps9.tagTest 15 := by decide +kernel
theorem tag_9_16 : caps9.tagTest 16 := by decide +kernel
theorem tag_9_17 : caps9.tagTest 17 := by decide +kernel
theorem tag_9_18 : caps9.tagTest 18 := by decide +kernel
theorem tag_9_19 : caps9.tagTest 19 := by decide +kernel
theorem tag_9_20 : caps9.tagTest 20 := by decide +kernel
theorem tag_9_21 : caps9.tagTest 21 := by decide +kernel
theorem stay_9_8 : fast9.test 8 := by decide +kernel
theorem stay_9_9 : fast9.test 9 := by decide +kernel
theorem stay_9_10 : fast9.test 10 := by decide +kernel
theorem stay_9_11 : fast9.test 11 := by decide +kernel
theorem stay_9_12 : fast9.test 12 := by decide +kernel
theorem stay_9_13 : fast9.test 13 := by decide +kernel
theorem stay_9_14 : fast9.test 14 := by decide +kernel
theorem stay_9_15 : fast9.test 15 := by decide +kernel
theorem stay_9_16 : fast9.test 16 := by decide +kernel
theorem stay_9_17 : fast9.test 17 := by decide +kernel
theorem stay_9_18 : fast9.test 18 := by decide +kernel
theorem stay_9_19 : fast9.test 19 := by decide +kernel
theorem stay_9_20 : fast9.test 20 := by decide +kernel
theorem stay_9_21 : fast9.test 21 := by decide +kernel

theorem checked9 : Certified caps9 := by
  refine ⟨lines9,idle9,vectors9,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps9.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_9_8,tag_9_9,tag_9_10,tag_9_11,tag_9_12,tag_9_13,tag_9_14,
      tag_9_15,tag_9_16,tag_9_17,tag_9_18,tag_9_19,tag_9_20,tag_9_21,by simp⟩
  · apply checkStay table9
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast9.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_9_8,stay_9_9,stay_9_10,stay_9_11,stay_9_12,stay_9_13,stay_9_14,
      stay_9_15,stay_9_16,stay_9_17,stay_9_18,stay_9_19,stay_9_20,stay_9_21,by simp⟩

#print axioms checked9
end Erdos151.Cap21.Limit.StepThree
