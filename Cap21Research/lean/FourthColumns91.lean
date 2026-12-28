import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle91 : plan91.idleLine := by decide +kernel
theorem lines91 : caps91.side := by decide +kernel
theorem vectors91 : plan91.vectors := by decide +kernel
theorem table91 : fast91.checked := by decide +kernel

theorem tag_91_8 : caps91.tagTest 8 := by decide +kernel
theorem tag_91_9 : caps91.tagTest 9 := by decide +kernel
theorem tag_91_10 : caps91.tagTest 10 := by decide +kernel
theorem tag_91_11 : caps91.tagTest 11 := by decide +kernel
theorem tag_91_12 : caps91.tagTest 12 := by decide +kernel
theorem tag_91_13 : caps91.tagTest 13 := by decide +kernel
theorem tag_91_14 : caps91.tagTest 14 := by decide +kernel
theorem tag_91_15 : caps91.tagTest 15 := by decide +kernel
theorem tag_91_16 : caps91.tagTest 16 := by decide +kernel
theorem tag_91_17 : caps91.tagTest 17 := by decide +kernel
theorem tag_91_18 : caps91.tagTest 18 := by decide +kernel
theorem tag_91_19 : caps91.tagTest 19 := by decide +kernel
theorem tag_91_20 : caps91.tagTest 20 := by decide +kernel
theorem tag_91_21 : caps91.tagTest 21 := by decide +kernel
theorem stay_91_8 : fast91.test 8 := by decide +kernel
theorem stay_91_9 : fast91.test 9 := by decide +kernel
theorem stay_91_10 : fast91.test 10 := by decide +kernel
theorem stay_91_11 : fast91.test 11 := by decide +kernel
theorem stay_91_12 : fast91.test 12 := by decide +kernel
theorem stay_91_13 : fast91.test 13 := by decide +kernel
theorem stay_91_14 : fast91.test 14 := by decide +kernel
theorem stay_91_15 : fast91.test 15 := by decide +kernel
theorem stay_91_16 : fast91.test 16 := by decide +kernel
theorem stay_91_17 : fast91.test 17 := by decide +kernel
theorem stay_91_18 : fast91.test 18 := by decide +kernel
theorem stay_91_19 : fast91.test 19 := by decide +kernel
theorem stay_91_20 : fast91.test 20 := by decide +kernel
theorem stay_91_21 : fast91.test 21 := by decide +kernel

theorem checked91 : Certified caps91 := by
  refine ⟨lines91,idle91,vectors91,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps91.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_91_8,tag_91_9,tag_91_10,tag_91_11,tag_91_12,tag_91_13,tag_91_14,
      tag_91_15,tag_91_16,tag_91_17,tag_91_18,tag_91_19,tag_91_20,tag_91_21,by simp⟩
  · apply checkStay table91
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast91.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_91_8,stay_91_9,stay_91_10,stay_91_11,stay_91_12,stay_91_13,stay_91_14,
      stay_91_15,stay_91_16,stay_91_17,stay_91_18,stay_91_19,stay_91_20,stay_91_21,by simp⟩

#print axioms checked91
end Erdos151.Cap21.Limit.StepFour
