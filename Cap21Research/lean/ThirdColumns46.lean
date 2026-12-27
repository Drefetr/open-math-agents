import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle46 : plan46.idleLine := by decide +kernel
theorem lines46 : caps46.side := by decide +kernel
theorem vectors46 : plan46.vectors := by decide +kernel
theorem table46 : fast46.checked := by decide +kernel

theorem tag_46_8 : caps46.tagTest 8 := by decide +kernel
theorem tag_46_9 : caps46.tagTest 9 := by decide +kernel
theorem tag_46_10 : caps46.tagTest 10 := by decide +kernel
theorem tag_46_11 : caps46.tagTest 11 := by decide +kernel
theorem tag_46_12 : caps46.tagTest 12 := by decide +kernel
theorem tag_46_13 : caps46.tagTest 13 := by decide +kernel
theorem tag_46_14 : caps46.tagTest 14 := by decide +kernel
theorem tag_46_15 : caps46.tagTest 15 := by decide +kernel
theorem tag_46_16 : caps46.tagTest 16 := by decide +kernel
theorem tag_46_17 : caps46.tagTest 17 := by decide +kernel
theorem tag_46_18 : caps46.tagTest 18 := by decide +kernel
theorem tag_46_19 : caps46.tagTest 19 := by decide +kernel
theorem tag_46_20 : caps46.tagTest 20 := by decide +kernel
theorem tag_46_21 : caps46.tagTest 21 := by decide +kernel
theorem stay_46_8 : fast46.test 8 := by decide +kernel
theorem stay_46_9 : fast46.test 9 := by decide +kernel
theorem stay_46_10 : fast46.test 10 := by decide +kernel
theorem stay_46_11 : fast46.test 11 := by decide +kernel
theorem stay_46_12 : fast46.test 12 := by decide +kernel
theorem stay_46_13 : fast46.test 13 := by decide +kernel
theorem stay_46_14 : fast46.test 14 := by decide +kernel
theorem stay_46_15 : fast46.test 15 := by decide +kernel
theorem stay_46_16 : fast46.test 16 := by decide +kernel
theorem stay_46_17 : fast46.test 17 := by decide +kernel
theorem stay_46_18 : fast46.test 18 := by decide +kernel
theorem stay_46_19 : fast46.test 19 := by decide +kernel
theorem stay_46_20 : fast46.test 20 := by decide +kernel
theorem stay_46_21 : fast46.test 21 := by decide +kernel

theorem checked46 : Certified caps46 := by
  refine ⟨lines46,idle46,vectors46,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps46.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_46_8,tag_46_9,tag_46_10,tag_46_11,tag_46_12,tag_46_13,tag_46_14,
      tag_46_15,tag_46_16,tag_46_17,tag_46_18,tag_46_19,tag_46_20,tag_46_21,by simp⟩
  · apply checkStay table46
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast46.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_46_8,stay_46_9,stay_46_10,stay_46_11,stay_46_12,stay_46_13,stay_46_14,
      stay_46_15,stay_46_16,stay_46_17,stay_46_18,stay_46_19,stay_46_20,stay_46_21,by simp⟩

#print axioms checked46
end Erdos151.Cap21.Limit.StepThree
