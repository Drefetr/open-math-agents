import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle107 : plan107.idleLine := by decide +kernel
theorem lines107 : caps107.side := by decide +kernel
theorem vectors107 : plan107.vectors := by decide +kernel
theorem table107 : fast107.checked := by decide +kernel

theorem tag_107_8 : caps107.tagTest 8 := by decide +kernel
theorem tag_107_9 : caps107.tagTest 9 := by decide +kernel
theorem tag_107_10 : caps107.tagTest 10 := by decide +kernel
theorem tag_107_11 : caps107.tagTest 11 := by decide +kernel
theorem tag_107_12 : caps107.tagTest 12 := by decide +kernel
theorem tag_107_13 : caps107.tagTest 13 := by decide +kernel
theorem tag_107_14 : caps107.tagTest 14 := by decide +kernel
theorem tag_107_15 : caps107.tagTest 15 := by decide +kernel
theorem tag_107_16 : caps107.tagTest 16 := by decide +kernel
theorem tag_107_17 : caps107.tagTest 17 := by decide +kernel
theorem tag_107_18 : caps107.tagTest 18 := by decide +kernel
theorem tag_107_19 : caps107.tagTest 19 := by decide +kernel
theorem tag_107_20 : caps107.tagTest 20 := by decide +kernel
theorem tag_107_21 : caps107.tagTest 21 := by decide +kernel
theorem stay_107_8 : fast107.test 8 := by decide +kernel
theorem stay_107_9 : fast107.test 9 := by decide +kernel
theorem stay_107_10 : fast107.test 10 := by decide +kernel
theorem stay_107_11 : fast107.test 11 := by decide +kernel
theorem stay_107_12 : fast107.test 12 := by decide +kernel
theorem stay_107_13 : fast107.test 13 := by decide +kernel
theorem stay_107_14 : fast107.test 14 := by decide +kernel
theorem stay_107_15 : fast107.test 15 := by decide +kernel
theorem stay_107_16 : fast107.test 16 := by decide +kernel
theorem stay_107_17 : fast107.test 17 := by decide +kernel
theorem stay_107_18 : fast107.test 18 := by decide +kernel
theorem stay_107_19 : fast107.test 19 := by decide +kernel
theorem stay_107_20 : fast107.test 20 := by decide +kernel
theorem stay_107_21 : fast107.test 21 := by decide +kernel

theorem checked107 : Certified caps107 := by
  refine ⟨lines107,idle107,vectors107,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps107.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_107_8,tag_107_9,tag_107_10,tag_107_11,tag_107_12,tag_107_13,tag_107_14,
      tag_107_15,tag_107_16,tag_107_17,tag_107_18,tag_107_19,tag_107_20,tag_107_21,by simp⟩
  · apply checkStay table107
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast107.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_107_8,stay_107_9,stay_107_10,stay_107_11,stay_107_12,stay_107_13,stay_107_14,
      stay_107_15,stay_107_16,stay_107_17,stay_107_18,stay_107_19,stay_107_20,stay_107_21,by simp⟩

#print axioms checked107
end Erdos151.Cap21.Limit.StepFour
