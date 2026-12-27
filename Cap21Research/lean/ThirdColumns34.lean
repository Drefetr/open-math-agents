import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle34 : plan34.idleLine := by decide +kernel
theorem lines34 : caps34.side := by decide +kernel
theorem vectors34 : plan34.vectors := by decide +kernel
theorem table34 : fast34.checked := by decide +kernel

theorem tag_34_8 : caps34.tagTest 8 := by decide +kernel
theorem tag_34_9 : caps34.tagTest 9 := by decide +kernel
theorem tag_34_10 : caps34.tagTest 10 := by decide +kernel
theorem tag_34_11 : caps34.tagTest 11 := by decide +kernel
theorem tag_34_12 : caps34.tagTest 12 := by decide +kernel
theorem tag_34_13 : caps34.tagTest 13 := by decide +kernel
theorem tag_34_14 : caps34.tagTest 14 := by decide +kernel
theorem tag_34_15 : caps34.tagTest 15 := by decide +kernel
theorem tag_34_16 : caps34.tagTest 16 := by decide +kernel
theorem tag_34_17 : caps34.tagTest 17 := by decide +kernel
theorem tag_34_18 : caps34.tagTest 18 := by decide +kernel
theorem tag_34_19 : caps34.tagTest 19 := by decide +kernel
theorem tag_34_20 : caps34.tagTest 20 := by decide +kernel
theorem tag_34_21 : caps34.tagTest 21 := by decide +kernel
theorem stay_34_8 : fast34.test 8 := by decide +kernel
theorem stay_34_9 : fast34.test 9 := by decide +kernel
theorem stay_34_10 : fast34.test 10 := by decide +kernel
theorem stay_34_11 : fast34.test 11 := by decide +kernel
theorem stay_34_12 : fast34.test 12 := by decide +kernel
theorem stay_34_13 : fast34.test 13 := by decide +kernel
theorem stay_34_14 : fast34.test 14 := by decide +kernel
theorem stay_34_15 : fast34.test 15 := by decide +kernel
theorem stay_34_16 : fast34.test 16 := by decide +kernel
theorem stay_34_17 : fast34.test 17 := by decide +kernel
theorem stay_34_18 : fast34.test 18 := by decide +kernel
theorem stay_34_19 : fast34.test 19 := by decide +kernel
theorem stay_34_20 : fast34.test 20 := by decide +kernel
theorem stay_34_21 : fast34.test 21 := by decide +kernel

theorem checked34 : Certified caps34 := by
  refine ⟨lines34,idle34,vectors34,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps34.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_34_8,tag_34_9,tag_34_10,tag_34_11,tag_34_12,tag_34_13,tag_34_14,
      tag_34_15,tag_34_16,tag_34_17,tag_34_18,tag_34_19,tag_34_20,tag_34_21,by simp⟩
  · apply checkStay table34
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast34.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_34_8,stay_34_9,stay_34_10,stay_34_11,stay_34_12,stay_34_13,stay_34_14,
      stay_34_15,stay_34_16,stay_34_17,stay_34_18,stay_34_19,stay_34_20,stay_34_21,by simp⟩

#print axioms checked34
end Erdos151.Cap21.Limit.StepThree
