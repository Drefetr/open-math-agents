import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle83 : plan83.idleLine := by decide +kernel
theorem lines83 : caps83.side := by decide +kernel
theorem vectors83 : plan83.vectors := by decide +kernel
theorem table83 : fast83.checked := by decide +kernel

theorem tag_83_8 : caps83.tagTest 8 := by decide +kernel
theorem tag_83_9 : caps83.tagTest 9 := by decide +kernel
theorem tag_83_10 : caps83.tagTest 10 := by decide +kernel
theorem tag_83_11 : caps83.tagTest 11 := by decide +kernel
theorem tag_83_12 : caps83.tagTest 12 := by decide +kernel
theorem tag_83_13 : caps83.tagTest 13 := by decide +kernel
theorem tag_83_14 : caps83.tagTest 14 := by decide +kernel
theorem tag_83_15 : caps83.tagTest 15 := by decide +kernel
theorem tag_83_16 : caps83.tagTest 16 := by decide +kernel
theorem tag_83_17 : caps83.tagTest 17 := by decide +kernel
theorem tag_83_18 : caps83.tagTest 18 := by decide +kernel
theorem tag_83_19 : caps83.tagTest 19 := by decide +kernel
theorem tag_83_20 : caps83.tagTest 20 := by decide +kernel
theorem tag_83_21 : caps83.tagTest 21 := by decide +kernel
theorem stay_83_8 : fast83.test 8 := by decide +kernel
theorem stay_83_9 : fast83.test 9 := by decide +kernel
theorem stay_83_10 : fast83.test 10 := by decide +kernel
theorem stay_83_11 : fast83.test 11 := by decide +kernel
theorem stay_83_12 : fast83.test 12 := by decide +kernel
theorem stay_83_13 : fast83.test 13 := by decide +kernel
theorem stay_83_14 : fast83.test 14 := by decide +kernel
theorem stay_83_15 : fast83.test 15 := by decide +kernel
theorem stay_83_16 : fast83.test 16 := by decide +kernel
theorem stay_83_17 : fast83.test 17 := by decide +kernel
theorem stay_83_18 : fast83.test 18 := by decide +kernel
theorem stay_83_19 : fast83.test 19 := by decide +kernel
theorem stay_83_20 : fast83.test 20 := by decide +kernel
theorem stay_83_21 : fast83.test 21 := by decide +kernel

theorem checked83 : Certified caps83 := by
  refine ⟨lines83,idle83,vectors83,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps83.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_83_8,tag_83_9,tag_83_10,tag_83_11,tag_83_12,tag_83_13,tag_83_14,
      tag_83_15,tag_83_16,tag_83_17,tag_83_18,tag_83_19,tag_83_20,tag_83_21,by simp⟩
  · apply checkStay table83
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast83.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_83_8,stay_83_9,stay_83_10,stay_83_11,stay_83_12,stay_83_13,stay_83_14,
      stay_83_15,stay_83_16,stay_83_17,stay_83_18,stay_83_19,stay_83_20,stay_83_21,by simp⟩

#print axioms checked83
end Erdos151.Cap21.Limit.StepFour
