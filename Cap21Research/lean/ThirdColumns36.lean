import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle36 : plan36.idleLine := by decide +kernel
theorem lines36 : caps36.side := by decide +kernel
theorem vectors36 : plan36.vectors := by decide +kernel
theorem table36 : fast36.checked := by decide +kernel

theorem tag_36_8 : caps36.tagTest 8 := by decide +kernel
theorem tag_36_9 : caps36.tagTest 9 := by decide +kernel
theorem tag_36_10 : caps36.tagTest 10 := by decide +kernel
theorem tag_36_11 : caps36.tagTest 11 := by decide +kernel
theorem tag_36_12 : caps36.tagTest 12 := by decide +kernel
theorem tag_36_13 : caps36.tagTest 13 := by decide +kernel
theorem tag_36_14 : caps36.tagTest 14 := by decide +kernel
theorem tag_36_15 : caps36.tagTest 15 := by decide +kernel
theorem tag_36_16 : caps36.tagTest 16 := by decide +kernel
theorem tag_36_17 : caps36.tagTest 17 := by decide +kernel
theorem tag_36_18 : caps36.tagTest 18 := by decide +kernel
theorem tag_36_19 : caps36.tagTest 19 := by decide +kernel
theorem tag_36_20 : caps36.tagTest 20 := by decide +kernel
theorem tag_36_21 : caps36.tagTest 21 := by decide +kernel
theorem stay_36_8 : fast36.test 8 := by decide +kernel
theorem stay_36_9 : fast36.test 9 := by decide +kernel
theorem stay_36_10 : fast36.test 10 := by decide +kernel
theorem stay_36_11 : fast36.test 11 := by decide +kernel
theorem stay_36_12 : fast36.test 12 := by decide +kernel
theorem stay_36_13 : fast36.test 13 := by decide +kernel
theorem stay_36_14 : fast36.test 14 := by decide +kernel
theorem stay_36_15 : fast36.test 15 := by decide +kernel
theorem stay_36_16 : fast36.test 16 := by decide +kernel
theorem stay_36_17 : fast36.test 17 := by decide +kernel
theorem stay_36_18 : fast36.test 18 := by decide +kernel
theorem stay_36_19 : fast36.test 19 := by decide +kernel
theorem stay_36_20 : fast36.test 20 := by decide +kernel
theorem stay_36_21 : fast36.test 21 := by decide +kernel

theorem checked36 : Certified caps36 := by
  refine ⟨lines36,idle36,vectors36,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps36.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_36_8,tag_36_9,tag_36_10,tag_36_11,tag_36_12,tag_36_13,tag_36_14,
      tag_36_15,tag_36_16,tag_36_17,tag_36_18,tag_36_19,tag_36_20,tag_36_21,by simp⟩
  · apply checkStay table36
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast36.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_36_8,stay_36_9,stay_36_10,stay_36_11,stay_36_12,stay_36_13,stay_36_14,
      stay_36_15,stay_36_16,stay_36_17,stay_36_18,stay_36_19,stay_36_20,stay_36_21,by simp⟩

#print axioms checked36
end Erdos151.Cap21.Limit.StepThree
