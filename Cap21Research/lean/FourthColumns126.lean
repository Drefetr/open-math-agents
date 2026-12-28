import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle126 : plan126.idleLine := by decide +kernel
theorem lines126 : caps126.side := by decide +kernel
theorem vectors126 : plan126.vectors := by decide +kernel
theorem table126 : fast126.checked := by decide +kernel

theorem tag_126_8 : caps126.tagTest 8 := by decide +kernel
theorem tag_126_9 : caps126.tagTest 9 := by decide +kernel
theorem tag_126_10 : caps126.tagTest 10 := by decide +kernel
theorem tag_126_11 : caps126.tagTest 11 := by decide +kernel
theorem tag_126_12 : caps126.tagTest 12 := by decide +kernel
theorem tag_126_13 : caps126.tagTest 13 := by decide +kernel
theorem tag_126_14 : caps126.tagTest 14 := by decide +kernel
theorem tag_126_15 : caps126.tagTest 15 := by decide +kernel
theorem tag_126_16 : caps126.tagTest 16 := by decide +kernel
theorem tag_126_17 : caps126.tagTest 17 := by decide +kernel
theorem tag_126_18 : caps126.tagTest 18 := by decide +kernel
theorem tag_126_19 : caps126.tagTest 19 := by decide +kernel
theorem tag_126_20 : caps126.tagTest 20 := by decide +kernel
theorem tag_126_21 : caps126.tagTest 21 := by decide +kernel
theorem stay_126_8 : fast126.test 8 := by decide +kernel
theorem stay_126_9 : fast126.test 9 := by decide +kernel
theorem stay_126_10 : fast126.test 10 := by decide +kernel
theorem stay_126_11 : fast126.test 11 := by decide +kernel
theorem stay_126_12 : fast126.test 12 := by decide +kernel
theorem stay_126_13 : fast126.test 13 := by decide +kernel
theorem stay_126_14 : fast126.test 14 := by decide +kernel
theorem stay_126_15 : fast126.test 15 := by decide +kernel
theorem stay_126_16 : fast126.test 16 := by decide +kernel
theorem stay_126_17 : fast126.test 17 := by decide +kernel
theorem stay_126_18 : fast126.test 18 := by decide +kernel
theorem stay_126_19 : fast126.test 19 := by decide +kernel
theorem stay_126_20 : fast126.test 20 := by decide +kernel
theorem stay_126_21 : fast126.test 21 := by decide +kernel

theorem checked126 : Certified caps126 := by
  refine ⟨lines126,idle126,vectors126,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps126.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_126_8,tag_126_9,tag_126_10,tag_126_11,tag_126_12,tag_126_13,tag_126_14,
      tag_126_15,tag_126_16,tag_126_17,tag_126_18,tag_126_19,tag_126_20,tag_126_21,by simp⟩
  · apply checkStay table126
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast126.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_126_8,stay_126_9,stay_126_10,stay_126_11,stay_126_12,stay_126_13,stay_126_14,
      stay_126_15,stay_126_16,stay_126_17,stay_126_18,stay_126_19,stay_126_20,stay_126_21,by simp⟩

#print axioms checked126
end Erdos151.Cap21.Limit.StepFour
