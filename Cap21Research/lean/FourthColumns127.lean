import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle127 : plan127.idleLine := by decide +kernel
theorem lines127 : caps127.side := by decide +kernel
theorem vectors127 : plan127.vectors := by decide +kernel
theorem table127 : fast127.checked := by decide +kernel

theorem tag_127_8 : caps127.tagTest 8 := by decide +kernel
theorem tag_127_9 : caps127.tagTest 9 := by decide +kernel
theorem tag_127_10 : caps127.tagTest 10 := by decide +kernel
theorem tag_127_11 : caps127.tagTest 11 := by decide +kernel
theorem tag_127_12 : caps127.tagTest 12 := by decide +kernel
theorem tag_127_13 : caps127.tagTest 13 := by decide +kernel
theorem tag_127_14 : caps127.tagTest 14 := by decide +kernel
theorem tag_127_15 : caps127.tagTest 15 := by decide +kernel
theorem tag_127_16 : caps127.tagTest 16 := by decide +kernel
theorem tag_127_17 : caps127.tagTest 17 := by decide +kernel
theorem tag_127_18 : caps127.tagTest 18 := by decide +kernel
theorem tag_127_19 : caps127.tagTest 19 := by decide +kernel
theorem tag_127_20 : caps127.tagTest 20 := by decide +kernel
theorem tag_127_21 : caps127.tagTest 21 := by decide +kernel
theorem stay_127_8 : fast127.test 8 := by decide +kernel
theorem stay_127_9 : fast127.test 9 := by decide +kernel
theorem stay_127_10 : fast127.test 10 := by decide +kernel
theorem stay_127_11 : fast127.test 11 := by decide +kernel
theorem stay_127_12 : fast127.test 12 := by decide +kernel
theorem stay_127_13 : fast127.test 13 := by decide +kernel
theorem stay_127_14 : fast127.test 14 := by decide +kernel
theorem stay_127_15 : fast127.test 15 := by decide +kernel
theorem stay_127_16 : fast127.test 16 := by decide +kernel
theorem stay_127_17 : fast127.test 17 := by decide +kernel
theorem stay_127_18 : fast127.test 18 := by decide +kernel
theorem stay_127_19 : fast127.test 19 := by decide +kernel
theorem stay_127_20 : fast127.test 20 := by decide +kernel
theorem stay_127_21 : fast127.test 21 := by decide +kernel

theorem checked127 : Certified caps127 := by
  refine ⟨lines127,idle127,vectors127,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps127.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_127_8,tag_127_9,tag_127_10,tag_127_11,tag_127_12,tag_127_13,tag_127_14,
      tag_127_15,tag_127_16,tag_127_17,tag_127_18,tag_127_19,tag_127_20,tag_127_21,by simp⟩
  · apply checkStay table127
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast127.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_127_8,stay_127_9,stay_127_10,stay_127_11,stay_127_12,stay_127_13,stay_127_14,
      stay_127_15,stay_127_16,stay_127_17,stay_127_18,stay_127_19,stay_127_20,stay_127_21,by simp⟩

#print axioms checked127
end Erdos151.Cap21.Limit.StepFour
