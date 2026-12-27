import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle33 : plan33.idleLine := by decide +kernel
theorem lines33 : caps33.side := by decide +kernel
theorem vectors33 : plan33.vectors := by decide +kernel
theorem table33 : fast33.checked := by decide +kernel

theorem tag_33_8 : caps33.tagTest 8 := by decide +kernel
theorem tag_33_9 : caps33.tagTest 9 := by decide +kernel
theorem tag_33_10 : caps33.tagTest 10 := by decide +kernel
theorem tag_33_11 : caps33.tagTest 11 := by decide +kernel
theorem tag_33_12 : caps33.tagTest 12 := by decide +kernel
theorem tag_33_13 : caps33.tagTest 13 := by decide +kernel
theorem tag_33_14 : caps33.tagTest 14 := by decide +kernel
theorem tag_33_15 : caps33.tagTest 15 := by decide +kernel
theorem tag_33_16 : caps33.tagTest 16 := by decide +kernel
theorem tag_33_17 : caps33.tagTest 17 := by decide +kernel
theorem tag_33_18 : caps33.tagTest 18 := by decide +kernel
theorem tag_33_19 : caps33.tagTest 19 := by decide +kernel
theorem tag_33_20 : caps33.tagTest 20 := by decide +kernel
theorem tag_33_21 : caps33.tagTest 21 := by decide +kernel
theorem stay_33_8 : fast33.test 8 := by decide +kernel
theorem stay_33_9 : fast33.test 9 := by decide +kernel
theorem stay_33_10 : fast33.test 10 := by decide +kernel
theorem stay_33_11 : fast33.test 11 := by decide +kernel
theorem stay_33_12 : fast33.test 12 := by decide +kernel
theorem stay_33_13 : fast33.test 13 := by decide +kernel
theorem stay_33_14 : fast33.test 14 := by decide +kernel
theorem stay_33_15 : fast33.test 15 := by decide +kernel
theorem stay_33_16 : fast33.test 16 := by decide +kernel
theorem stay_33_17 : fast33.test 17 := by decide +kernel
theorem stay_33_18 : fast33.test 18 := by decide +kernel
theorem stay_33_19 : fast33.test 19 := by decide +kernel
theorem stay_33_20 : fast33.test 20 := by decide +kernel
theorem stay_33_21 : fast33.test 21 := by decide +kernel

theorem checked33 : Certified caps33 := by
  refine ⟨lines33,idle33,vectors33,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps33.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_33_8,tag_33_9,tag_33_10,tag_33_11,tag_33_12,tag_33_13,tag_33_14,
      tag_33_15,tag_33_16,tag_33_17,tag_33_18,tag_33_19,tag_33_20,tag_33_21,by simp⟩
  · apply checkStay table33
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast33.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_33_8,stay_33_9,stay_33_10,stay_33_11,stay_33_12,stay_33_13,stay_33_14,
      stay_33_15,stay_33_16,stay_33_17,stay_33_18,stay_33_19,stay_33_20,stay_33_21,by simp⟩

#print axioms checked33
end Erdos151.Cap21.Limit.StepThree
