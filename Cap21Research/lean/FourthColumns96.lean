import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle96 : plan96.idleLine := by decide +kernel
theorem lines96 : caps96.side := by decide +kernel
theorem vectors96 : plan96.vectors := by decide +kernel
theorem table96 : fast96.checked := by decide +kernel

theorem tag_96_8 : caps96.tagTest 8 := by decide +kernel
theorem tag_96_9 : caps96.tagTest 9 := by decide +kernel
theorem tag_96_10 : caps96.tagTest 10 := by decide +kernel
theorem tag_96_11 : caps96.tagTest 11 := by decide +kernel
theorem tag_96_12 : caps96.tagTest 12 := by decide +kernel
theorem tag_96_13 : caps96.tagTest 13 := by decide +kernel
theorem tag_96_14 : caps96.tagTest 14 := by decide +kernel
theorem tag_96_15 : caps96.tagTest 15 := by decide +kernel
theorem tag_96_16 : caps96.tagTest 16 := by decide +kernel
theorem tag_96_17 : caps96.tagTest 17 := by decide +kernel
theorem tag_96_18 : caps96.tagTest 18 := by decide +kernel
theorem tag_96_19 : caps96.tagTest 19 := by decide +kernel
theorem tag_96_20 : caps96.tagTest 20 := by decide +kernel
theorem tag_96_21 : caps96.tagTest 21 := by decide +kernel
theorem stay_96_8 : fast96.test 8 := by decide +kernel
theorem stay_96_9 : fast96.test 9 := by decide +kernel
theorem stay_96_10 : fast96.test 10 := by decide +kernel
theorem stay_96_11 : fast96.test 11 := by decide +kernel
theorem stay_96_12 : fast96.test 12 := by decide +kernel
theorem stay_96_13 : fast96.test 13 := by decide +kernel
theorem stay_96_14 : fast96.test 14 := by decide +kernel
theorem stay_96_15 : fast96.test 15 := by decide +kernel
theorem stay_96_16 : fast96.test 16 := by decide +kernel
theorem stay_96_17 : fast96.test 17 := by decide +kernel
theorem stay_96_18 : fast96.test 18 := by decide +kernel
theorem stay_96_19 : fast96.test 19 := by decide +kernel
theorem stay_96_20 : fast96.test 20 := by decide +kernel
theorem stay_96_21 : fast96.test 21 := by decide +kernel

theorem checked96 : Certified caps96 := by
  refine ⟨lines96,idle96,vectors96,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps96.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_96_8,tag_96_9,tag_96_10,tag_96_11,tag_96_12,tag_96_13,tag_96_14,
      tag_96_15,tag_96_16,tag_96_17,tag_96_18,tag_96_19,tag_96_20,tag_96_21,by simp⟩
  · apply checkStay table96
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast96.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_96_8,stay_96_9,stay_96_10,stay_96_11,stay_96_12,stay_96_13,stay_96_14,
      stay_96_15,stay_96_16,stay_96_17,stay_96_18,stay_96_19,stay_96_20,stay_96_21,by simp⟩

#print axioms checked96
end Erdos151.Cap21.Limit.StepFour
