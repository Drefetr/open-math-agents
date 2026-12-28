import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle104 : plan104.idleLine := by decide +kernel
theorem lines104 : caps104.side := by decide +kernel
theorem vectors104 : plan104.vectors := by decide +kernel
theorem table104 : fast104.checked := by decide +kernel

theorem tag_104_8 : caps104.tagTest 8 := by decide +kernel
theorem tag_104_9 : caps104.tagTest 9 := by decide +kernel
theorem tag_104_10 : caps104.tagTest 10 := by decide +kernel
theorem tag_104_11 : caps104.tagTest 11 := by decide +kernel
theorem tag_104_12 : caps104.tagTest 12 := by decide +kernel
theorem tag_104_13 : caps104.tagTest 13 := by decide +kernel
theorem tag_104_14 : caps104.tagTest 14 := by decide +kernel
theorem tag_104_15 : caps104.tagTest 15 := by decide +kernel
theorem tag_104_16 : caps104.tagTest 16 := by decide +kernel
theorem tag_104_17 : caps104.tagTest 17 := by decide +kernel
theorem tag_104_18 : caps104.tagTest 18 := by decide +kernel
theorem tag_104_19 : caps104.tagTest 19 := by decide +kernel
theorem tag_104_20 : caps104.tagTest 20 := by decide +kernel
theorem tag_104_21 : caps104.tagTest 21 := by decide +kernel
theorem stay_104_8 : fast104.test 8 := by decide +kernel
theorem stay_104_9 : fast104.test 9 := by decide +kernel
theorem stay_104_10 : fast104.test 10 := by decide +kernel
theorem stay_104_11 : fast104.test 11 := by decide +kernel
theorem stay_104_12 : fast104.test 12 := by decide +kernel
theorem stay_104_13 : fast104.test 13 := by decide +kernel
theorem stay_104_14 : fast104.test 14 := by decide +kernel
theorem stay_104_15 : fast104.test 15 := by decide +kernel
theorem stay_104_16 : fast104.test 16 := by decide +kernel
theorem stay_104_17 : fast104.test 17 := by decide +kernel
theorem stay_104_18 : fast104.test 18 := by decide +kernel
theorem stay_104_19 : fast104.test 19 := by decide +kernel
theorem stay_104_20 : fast104.test 20 := by decide +kernel
theorem stay_104_21 : fast104.test 21 := by decide +kernel

theorem checked104 : Certified caps104 := by
  refine ⟨lines104,idle104,vectors104,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps104.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_104_8,tag_104_9,tag_104_10,tag_104_11,tag_104_12,tag_104_13,tag_104_14,
      tag_104_15,tag_104_16,tag_104_17,tag_104_18,tag_104_19,tag_104_20,tag_104_21,by simp⟩
  · apply checkStay table104
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast104.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_104_8,stay_104_9,stay_104_10,stay_104_11,stay_104_12,stay_104_13,stay_104_14,
      stay_104_15,stay_104_16,stay_104_17,stay_104_18,stay_104_19,stay_104_20,stay_104_21,by simp⟩

#print axioms checked104
end Erdos151.Cap21.Limit.StepFour
