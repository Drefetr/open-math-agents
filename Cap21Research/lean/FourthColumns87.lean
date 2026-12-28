import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle87 : plan87.idleLine := by decide +kernel
theorem lines87 : caps87.side := by decide +kernel
theorem vectors87 : plan87.vectors := by decide +kernel
theorem table87 : fast87.checked := by decide +kernel

theorem tag_87_8 : caps87.tagTest 8 := by decide +kernel
theorem tag_87_9 : caps87.tagTest 9 := by decide +kernel
theorem tag_87_10 : caps87.tagTest 10 := by decide +kernel
theorem tag_87_11 : caps87.tagTest 11 := by decide +kernel
theorem tag_87_12 : caps87.tagTest 12 := by decide +kernel
theorem tag_87_13 : caps87.tagTest 13 := by decide +kernel
theorem tag_87_14 : caps87.tagTest 14 := by decide +kernel
theorem tag_87_15 : caps87.tagTest 15 := by decide +kernel
theorem tag_87_16 : caps87.tagTest 16 := by decide +kernel
theorem tag_87_17 : caps87.tagTest 17 := by decide +kernel
theorem tag_87_18 : caps87.tagTest 18 := by decide +kernel
theorem tag_87_19 : caps87.tagTest 19 := by decide +kernel
theorem tag_87_20 : caps87.tagTest 20 := by decide +kernel
theorem tag_87_21 : caps87.tagTest 21 := by decide +kernel
theorem stay_87_8 : fast87.test 8 := by decide +kernel
theorem stay_87_9 : fast87.test 9 := by decide +kernel
theorem stay_87_10 : fast87.test 10 := by decide +kernel
theorem stay_87_11 : fast87.test 11 := by decide +kernel
theorem stay_87_12 : fast87.test 12 := by decide +kernel
theorem stay_87_13 : fast87.test 13 := by decide +kernel
theorem stay_87_14 : fast87.test 14 := by decide +kernel
theorem stay_87_15 : fast87.test 15 := by decide +kernel
theorem stay_87_16 : fast87.test 16 := by decide +kernel
theorem stay_87_17 : fast87.test 17 := by decide +kernel
theorem stay_87_18 : fast87.test 18 := by decide +kernel
theorem stay_87_19 : fast87.test 19 := by decide +kernel
theorem stay_87_20 : fast87.test 20 := by decide +kernel
theorem stay_87_21 : fast87.test 21 := by decide +kernel

theorem checked87 : Certified caps87 := by
  refine ⟨lines87,idle87,vectors87,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps87.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_87_8,tag_87_9,tag_87_10,tag_87_11,tag_87_12,tag_87_13,tag_87_14,
      tag_87_15,tag_87_16,tag_87_17,tag_87_18,tag_87_19,tag_87_20,tag_87_21,by simp⟩
  · apply checkStay table87
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast87.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_87_8,stay_87_9,stay_87_10,stay_87_11,stay_87_12,stay_87_13,stay_87_14,
      stay_87_15,stay_87_16,stay_87_17,stay_87_18,stay_87_19,stay_87_20,stay_87_21,by simp⟩

#print axioms checked87
end Erdos151.Cap21.Limit.StepFour
