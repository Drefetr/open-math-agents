import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle111 : plan111.idleLine := by decide +kernel
theorem lines111 : caps111.side := by decide +kernel
theorem vectors111 : plan111.vectors := by decide +kernel
theorem table111 : fast111.checked := by decide +kernel

theorem tag_111_8 : caps111.tagTest 8 := by decide +kernel
theorem tag_111_9 : caps111.tagTest 9 := by decide +kernel
theorem tag_111_10 : caps111.tagTest 10 := by decide +kernel
theorem tag_111_11 : caps111.tagTest 11 := by decide +kernel
theorem tag_111_12 : caps111.tagTest 12 := by decide +kernel
theorem tag_111_13 : caps111.tagTest 13 := by decide +kernel
theorem tag_111_14 : caps111.tagTest 14 := by decide +kernel
theorem tag_111_15 : caps111.tagTest 15 := by decide +kernel
theorem tag_111_16 : caps111.tagTest 16 := by decide +kernel
theorem tag_111_17 : caps111.tagTest 17 := by decide +kernel
theorem tag_111_18 : caps111.tagTest 18 := by decide +kernel
theorem tag_111_19 : caps111.tagTest 19 := by decide +kernel
theorem tag_111_20 : caps111.tagTest 20 := by decide +kernel
theorem tag_111_21 : caps111.tagTest 21 := by decide +kernel
theorem stay_111_8 : fast111.test 8 := by decide +kernel
theorem stay_111_9 : fast111.test 9 := by decide +kernel
theorem stay_111_10 : fast111.test 10 := by decide +kernel
theorem stay_111_11 : fast111.test 11 := by decide +kernel
theorem stay_111_12 : fast111.test 12 := by decide +kernel
theorem stay_111_13 : fast111.test 13 := by decide +kernel
theorem stay_111_14 : fast111.test 14 := by decide +kernel
theorem stay_111_15 : fast111.test 15 := by decide +kernel
theorem stay_111_16 : fast111.test 16 := by decide +kernel
theorem stay_111_17 : fast111.test 17 := by decide +kernel
theorem stay_111_18 : fast111.test 18 := by decide +kernel
theorem stay_111_19 : fast111.test 19 := by decide +kernel
theorem stay_111_20 : fast111.test 20 := by decide +kernel
theorem stay_111_21 : fast111.test 21 := by decide +kernel

theorem checked111 : Certified caps111 := by
  refine ⟨lines111,idle111,vectors111,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps111.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_111_8,tag_111_9,tag_111_10,tag_111_11,tag_111_12,tag_111_13,tag_111_14,
      tag_111_15,tag_111_16,tag_111_17,tag_111_18,tag_111_19,tag_111_20,tag_111_21,by simp⟩
  · apply checkStay table111
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast111.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_111_8,stay_111_9,stay_111_10,stay_111_11,stay_111_12,stay_111_13,stay_111_14,
      stay_111_15,stay_111_16,stay_111_17,stay_111_18,stay_111_19,stay_111_20,stay_111_21,by simp⟩

#print axioms checked111
end Erdos151.Cap21.Limit.StepFour
