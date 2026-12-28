import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle100 : plan100.idleLine := by decide +kernel
theorem lines100 : caps100.side := by decide +kernel
theorem vectors100 : plan100.vectors := by decide +kernel
theorem table100 : fast100.checked := by decide +kernel

theorem tag_100_8 : caps100.tagTest 8 := by decide +kernel
theorem tag_100_9 : caps100.tagTest 9 := by decide +kernel
theorem tag_100_10 : caps100.tagTest 10 := by decide +kernel
theorem tag_100_11 : caps100.tagTest 11 := by decide +kernel
theorem tag_100_12 : caps100.tagTest 12 := by decide +kernel
theorem tag_100_13 : caps100.tagTest 13 := by decide +kernel
theorem tag_100_14 : caps100.tagTest 14 := by decide +kernel
theorem tag_100_15 : caps100.tagTest 15 := by decide +kernel
theorem tag_100_16 : caps100.tagTest 16 := by decide +kernel
theorem tag_100_17 : caps100.tagTest 17 := by decide +kernel
theorem tag_100_18 : caps100.tagTest 18 := by decide +kernel
theorem tag_100_19 : caps100.tagTest 19 := by decide +kernel
theorem tag_100_20 : caps100.tagTest 20 := by decide +kernel
theorem tag_100_21 : caps100.tagTest 21 := by decide +kernel
theorem stay_100_8 : fast100.test 8 := by decide +kernel
theorem stay_100_9 : fast100.test 9 := by decide +kernel
theorem stay_100_10 : fast100.test 10 := by decide +kernel
theorem stay_100_11 : fast100.test 11 := by decide +kernel
theorem stay_100_12 : fast100.test 12 := by decide +kernel
theorem stay_100_13 : fast100.test 13 := by decide +kernel
theorem stay_100_14 : fast100.test 14 := by decide +kernel
theorem stay_100_15 : fast100.test 15 := by decide +kernel
theorem stay_100_16 : fast100.test 16 := by decide +kernel
theorem stay_100_17 : fast100.test 17 := by decide +kernel
theorem stay_100_18 : fast100.test 18 := by decide +kernel
theorem stay_100_19 : fast100.test 19 := by decide +kernel
theorem stay_100_20 : fast100.test 20 := by decide +kernel
theorem stay_100_21 : fast100.test 21 := by decide +kernel

theorem checked100 : Certified caps100 := by
  refine ⟨lines100,idle100,vectors100,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps100.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_100_8,tag_100_9,tag_100_10,tag_100_11,tag_100_12,tag_100_13,tag_100_14,
      tag_100_15,tag_100_16,tag_100_17,tag_100_18,tag_100_19,tag_100_20,tag_100_21,by simp⟩
  · apply checkStay table100
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast100.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_100_8,stay_100_9,stay_100_10,stay_100_11,stay_100_12,stay_100_13,stay_100_14,
      stay_100_15,stay_100_16,stay_100_17,stay_100_18,stay_100_19,stay_100_20,stay_100_21,by simp⟩

#print axioms checked100
end Erdos151.Cap21.Limit.StepFour
