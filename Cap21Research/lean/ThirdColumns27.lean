import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle27 : plan27.idleLine := by decide +kernel
theorem lines27 : caps27.side := by decide +kernel
theorem vectors27 : plan27.vectors := by decide +kernel
theorem table27 : fast27.checked := by decide +kernel

theorem tag_27_8 : caps27.tagTest 8 := by decide +kernel
theorem tag_27_9 : caps27.tagTest 9 := by decide +kernel
theorem tag_27_10 : caps27.tagTest 10 := by decide +kernel
theorem tag_27_11 : caps27.tagTest 11 := by decide +kernel
theorem tag_27_12 : caps27.tagTest 12 := by decide +kernel
theorem tag_27_13 : caps27.tagTest 13 := by decide +kernel
theorem tag_27_14 : caps27.tagTest 14 := by decide +kernel
theorem tag_27_15 : caps27.tagTest 15 := by decide +kernel
theorem tag_27_16 : caps27.tagTest 16 := by decide +kernel
theorem tag_27_17 : caps27.tagTest 17 := by decide +kernel
theorem tag_27_18 : caps27.tagTest 18 := by decide +kernel
theorem tag_27_19 : caps27.tagTest 19 := by decide +kernel
theorem tag_27_20 : caps27.tagTest 20 := by decide +kernel
theorem tag_27_21 : caps27.tagTest 21 := by decide +kernel
theorem stay_27_8 : fast27.test 8 := by decide +kernel
theorem stay_27_9 : fast27.test 9 := by decide +kernel
theorem stay_27_10 : fast27.test 10 := by decide +kernel
theorem stay_27_11 : fast27.test 11 := by decide +kernel
theorem stay_27_12 : fast27.test 12 := by decide +kernel
theorem stay_27_13 : fast27.test 13 := by decide +kernel
theorem stay_27_14 : fast27.test 14 := by decide +kernel
theorem stay_27_15 : fast27.test 15 := by decide +kernel
theorem stay_27_16 : fast27.test 16 := by decide +kernel
theorem stay_27_17 : fast27.test 17 := by decide +kernel
theorem stay_27_18 : fast27.test 18 := by decide +kernel
theorem stay_27_19 : fast27.test 19 := by decide +kernel
theorem stay_27_20 : fast27.test 20 := by decide +kernel
theorem stay_27_21 : fast27.test 21 := by decide +kernel

theorem checked27 : Certified caps27 := by
  refine ⟨lines27,idle27,vectors27,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps27.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_27_8,tag_27_9,tag_27_10,tag_27_11,tag_27_12,tag_27_13,tag_27_14,
      tag_27_15,tag_27_16,tag_27_17,tag_27_18,tag_27_19,tag_27_20,tag_27_21,by simp⟩
  · apply checkStay table27
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast27.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_27_8,stay_27_9,stay_27_10,stay_27_11,stay_27_12,stay_27_13,stay_27_14,
      stay_27_15,stay_27_16,stay_27_17,stay_27_18,stay_27_19,stay_27_20,stay_27_21,by simp⟩

#print axioms checked27
end Erdos151.Cap21.Limit.StepThree
