import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle56 : plan56.idleLine := by decide +kernel
theorem lines56 : caps56.side := by decide +kernel
theorem vectors56 : plan56.vectors := by decide +kernel
theorem table56 : fast56.checked := by decide +kernel

theorem tag_56_8 : caps56.tagTest 8 := by decide +kernel
theorem tag_56_9 : caps56.tagTest 9 := by decide +kernel
theorem tag_56_10 : caps56.tagTest 10 := by decide +kernel
theorem tag_56_11 : caps56.tagTest 11 := by decide +kernel
theorem tag_56_12 : caps56.tagTest 12 := by decide +kernel
theorem tag_56_13 : caps56.tagTest 13 := by decide +kernel
theorem tag_56_14 : caps56.tagTest 14 := by decide +kernel
theorem tag_56_15 : caps56.tagTest 15 := by decide +kernel
theorem tag_56_16 : caps56.tagTest 16 := by decide +kernel
theorem tag_56_17 : caps56.tagTest 17 := by decide +kernel
theorem tag_56_18 : caps56.tagTest 18 := by decide +kernel
theorem tag_56_19 : caps56.tagTest 19 := by decide +kernel
theorem tag_56_20 : caps56.tagTest 20 := by decide +kernel
theorem tag_56_21 : caps56.tagTest 21 := by decide +kernel
theorem stay_56_8 : fast56.test 8 := by decide +kernel
theorem stay_56_9 : fast56.test 9 := by decide +kernel
theorem stay_56_10 : fast56.test 10 := by decide +kernel
theorem stay_56_11 : fast56.test 11 := by decide +kernel
theorem stay_56_12 : fast56.test 12 := by decide +kernel
theorem stay_56_13 : fast56.test 13 := by decide +kernel
theorem stay_56_14 : fast56.test 14 := by decide +kernel
theorem stay_56_15 : fast56.test 15 := by decide +kernel
theorem stay_56_16 : fast56.test 16 := by decide +kernel
theorem stay_56_17 : fast56.test 17 := by decide +kernel
theorem stay_56_18 : fast56.test 18 := by decide +kernel
theorem stay_56_19 : fast56.test 19 := by decide +kernel
theorem stay_56_20 : fast56.test 20 := by decide +kernel
theorem stay_56_21 : fast56.test 21 := by decide +kernel

theorem checked56 : Certified caps56 := by
  refine ⟨lines56,idle56,vectors56,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps56.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_56_8,tag_56_9,tag_56_10,tag_56_11,tag_56_12,tag_56_13,tag_56_14,
      tag_56_15,tag_56_16,tag_56_17,tag_56_18,tag_56_19,tag_56_20,tag_56_21,by simp⟩
  · apply checkStay table56
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast56.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_56_8,stay_56_9,stay_56_10,stay_56_11,stay_56_12,stay_56_13,stay_56_14,
      stay_56_15,stay_56_16,stay_56_17,stay_56_18,stay_56_19,stay_56_20,stay_56_21,by simp⟩

#print axioms checked56
end Erdos151.Cap21.Limit.StepThree
