import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle119 : plan119.idleLine := by decide +kernel
theorem lines119 : caps119.side := by decide +kernel
theorem vectors119 : plan119.vectors := by decide +kernel
theorem table119 : fast119.checked := by decide +kernel

theorem tag_119_8 : caps119.tagTest 8 := by decide +kernel
theorem tag_119_9 : caps119.tagTest 9 := by decide +kernel
theorem tag_119_10 : caps119.tagTest 10 := by decide +kernel
theorem tag_119_11 : caps119.tagTest 11 := by decide +kernel
theorem tag_119_12 : caps119.tagTest 12 := by decide +kernel
theorem tag_119_13 : caps119.tagTest 13 := by decide +kernel
theorem tag_119_14 : caps119.tagTest 14 := by decide +kernel
theorem tag_119_15 : caps119.tagTest 15 := by decide +kernel
theorem tag_119_16 : caps119.tagTest 16 := by decide +kernel
theorem tag_119_17 : caps119.tagTest 17 := by decide +kernel
theorem tag_119_18 : caps119.tagTest 18 := by decide +kernel
theorem tag_119_19 : caps119.tagTest 19 := by decide +kernel
theorem tag_119_20 : caps119.tagTest 20 := by decide +kernel
theorem tag_119_21 : caps119.tagTest 21 := by decide +kernel
theorem stay_119_8 : fast119.test 8 := by decide +kernel
theorem stay_119_9 : fast119.test 9 := by decide +kernel
theorem stay_119_10 : fast119.test 10 := by decide +kernel
theorem stay_119_11 : fast119.test 11 := by decide +kernel
theorem stay_119_12 : fast119.test 12 := by decide +kernel
theorem stay_119_13 : fast119.test 13 := by decide +kernel
theorem stay_119_14 : fast119.test 14 := by decide +kernel
theorem stay_119_15 : fast119.test 15 := by decide +kernel
theorem stay_119_16 : fast119.test 16 := by decide +kernel
theorem stay_119_17 : fast119.test 17 := by decide +kernel
theorem stay_119_18 : fast119.test 18 := by decide +kernel
theorem stay_119_19 : fast119.test 19 := by decide +kernel
theorem stay_119_20 : fast119.test 20 := by decide +kernel
theorem stay_119_21 : fast119.test 21 := by decide +kernel

theorem checked119 : Certified caps119 := by
  refine ⟨lines119,idle119,vectors119,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps119.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_119_8,tag_119_9,tag_119_10,tag_119_11,tag_119_12,tag_119_13,tag_119_14,
      tag_119_15,tag_119_16,tag_119_17,tag_119_18,tag_119_19,tag_119_20,tag_119_21,by simp⟩
  · apply checkStay table119
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast119.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_119_8,stay_119_9,stay_119_10,stay_119_11,stay_119_12,stay_119_13,stay_119_14,
      stay_119_15,stay_119_16,stay_119_17,stay_119_18,stay_119_19,stay_119_20,stay_119_21,by simp⟩

#print axioms checked119
end Erdos151.Cap21.Limit.StepFour
