import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle50 : plan50.idleLine := by decide +kernel
theorem lines50 : caps50.side := by decide +kernel
theorem vectors50 : plan50.vectors := by decide +kernel
theorem table50 : fast50.checked := by decide +kernel

theorem tag_50_8 : caps50.tagTest 8 := by decide +kernel
theorem tag_50_9 : caps50.tagTest 9 := by decide +kernel
theorem tag_50_10 : caps50.tagTest 10 := by decide +kernel
theorem tag_50_11 : caps50.tagTest 11 := by decide +kernel
theorem tag_50_12 : caps50.tagTest 12 := by decide +kernel
theorem tag_50_13 : caps50.tagTest 13 := by decide +kernel
theorem tag_50_14 : caps50.tagTest 14 := by decide +kernel
theorem tag_50_15 : caps50.tagTest 15 := by decide +kernel
theorem tag_50_16 : caps50.tagTest 16 := by decide +kernel
theorem tag_50_17 : caps50.tagTest 17 := by decide +kernel
theorem tag_50_18 : caps50.tagTest 18 := by decide +kernel
theorem tag_50_19 : caps50.tagTest 19 := by decide +kernel
theorem tag_50_20 : caps50.tagTest 20 := by decide +kernel
theorem tag_50_21 : caps50.tagTest 21 := by decide +kernel
theorem stay_50_8 : fast50.test 8 := by decide +kernel
theorem stay_50_9 : fast50.test 9 := by decide +kernel
theorem stay_50_10 : fast50.test 10 := by decide +kernel
theorem stay_50_11 : fast50.test 11 := by decide +kernel
theorem stay_50_12 : fast50.test 12 := by decide +kernel
theorem stay_50_13 : fast50.test 13 := by decide +kernel
theorem stay_50_14 : fast50.test 14 := by decide +kernel
theorem stay_50_15 : fast50.test 15 := by decide +kernel
theorem stay_50_16 : fast50.test 16 := by decide +kernel
theorem stay_50_17 : fast50.test 17 := by decide +kernel
theorem stay_50_18 : fast50.test 18 := by decide +kernel
theorem stay_50_19 : fast50.test 19 := by decide +kernel
theorem stay_50_20 : fast50.test 20 := by decide +kernel
theorem stay_50_21 : fast50.test 21 := by decide +kernel

theorem checked50 : Certified caps50 := by
  refine ⟨lines50,idle50,vectors50,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps50.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_50_8,tag_50_9,tag_50_10,tag_50_11,tag_50_12,tag_50_13,tag_50_14,
      tag_50_15,tag_50_16,tag_50_17,tag_50_18,tag_50_19,tag_50_20,tag_50_21,by simp⟩
  · apply checkStay table50
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast50.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_50_8,stay_50_9,stay_50_10,stay_50_11,stay_50_12,stay_50_13,stay_50_14,
      stay_50_15,stay_50_16,stay_50_17,stay_50_18,stay_50_19,stay_50_20,stay_50_21,by simp⟩

#print axioms checked50
end Erdos151.Cap21.Limit.StepThree
