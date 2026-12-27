import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle21 : plan21.idleLine := by decide +kernel
theorem lines21 : caps21.side := by decide +kernel
theorem vectors21 : plan21.vectors := by decide +kernel
theorem table21 : fast21.checked := by decide +kernel

theorem tag_21_8 : caps21.tagTest 8 := by decide +kernel
theorem tag_21_9 : caps21.tagTest 9 := by decide +kernel
theorem tag_21_10 : caps21.tagTest 10 := by decide +kernel
theorem tag_21_11 : caps21.tagTest 11 := by decide +kernel
theorem tag_21_12 : caps21.tagTest 12 := by decide +kernel
theorem tag_21_13 : caps21.tagTest 13 := by decide +kernel
theorem tag_21_14 : caps21.tagTest 14 := by decide +kernel
theorem tag_21_15 : caps21.tagTest 15 := by decide +kernel
theorem tag_21_16 : caps21.tagTest 16 := by decide +kernel
theorem tag_21_17 : caps21.tagTest 17 := by decide +kernel
theorem tag_21_18 : caps21.tagTest 18 := by decide +kernel
theorem tag_21_19 : caps21.tagTest 19 := by decide +kernel
theorem tag_21_20 : caps21.tagTest 20 := by decide +kernel
theorem tag_21_21 : caps21.tagTest 21 := by decide +kernel
theorem stay_21_8 : fast21.test 8 := by decide +kernel
theorem stay_21_9 : fast21.test 9 := by decide +kernel
theorem stay_21_10 : fast21.test 10 := by decide +kernel
theorem stay_21_11 : fast21.test 11 := by decide +kernel
theorem stay_21_12 : fast21.test 12 := by decide +kernel
theorem stay_21_13 : fast21.test 13 := by decide +kernel
theorem stay_21_14 : fast21.test 14 := by decide +kernel
theorem stay_21_15 : fast21.test 15 := by decide +kernel
theorem stay_21_16 : fast21.test 16 := by decide +kernel
theorem stay_21_17 : fast21.test 17 := by decide +kernel
theorem stay_21_18 : fast21.test 18 := by decide +kernel
theorem stay_21_19 : fast21.test 19 := by decide +kernel
theorem stay_21_20 : fast21.test 20 := by decide +kernel
theorem stay_21_21 : fast21.test 21 := by decide +kernel

theorem checked21 : Certified caps21 := by
  refine ⟨lines21,idle21,vectors21,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps21.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_21_8,tag_21_9,tag_21_10,tag_21_11,tag_21_12,tag_21_13,tag_21_14,
      tag_21_15,tag_21_16,tag_21_17,tag_21_18,tag_21_19,tag_21_20,tag_21_21,by simp⟩
  · apply checkStay table21
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast21.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_21_8,stay_21_9,stay_21_10,stay_21_11,stay_21_12,stay_21_13,stay_21_14,
      stay_21_15,stay_21_16,stay_21_17,stay_21_18,stay_21_19,stay_21_20,stay_21_21,by simp⟩

#print axioms checked21
end Erdos151.Cap21.Limit.StepThree
