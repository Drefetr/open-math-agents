import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle64 : plan64.idleLine := by decide +kernel
theorem lines64 : caps64.side := by decide +kernel
theorem vectors64 : plan64.vectors := by decide +kernel
theorem table64 : fast64.checked := by decide +kernel

theorem tag_64_8 : caps64.tagTest 8 := by decide +kernel
theorem tag_64_9 : caps64.tagTest 9 := by decide +kernel
theorem tag_64_10 : caps64.tagTest 10 := by decide +kernel
theorem tag_64_11 : caps64.tagTest 11 := by decide +kernel
theorem tag_64_12 : caps64.tagTest 12 := by decide +kernel
theorem tag_64_13 : caps64.tagTest 13 := by decide +kernel
theorem tag_64_14 : caps64.tagTest 14 := by decide +kernel
theorem tag_64_15 : caps64.tagTest 15 := by decide +kernel
theorem tag_64_16 : caps64.tagTest 16 := by decide +kernel
theorem tag_64_17 : caps64.tagTest 17 := by decide +kernel
theorem tag_64_18 : caps64.tagTest 18 := by decide +kernel
theorem tag_64_19 : caps64.tagTest 19 := by decide +kernel
theorem tag_64_20 : caps64.tagTest 20 := by decide +kernel
theorem tag_64_21 : caps64.tagTest 21 := by decide +kernel
theorem stay_64_8 : fast64.test 8 := by decide +kernel
theorem stay_64_9 : fast64.test 9 := by decide +kernel
theorem stay_64_10 : fast64.test 10 := by decide +kernel
theorem stay_64_11 : fast64.test 11 := by decide +kernel
theorem stay_64_12 : fast64.test 12 := by decide +kernel
theorem stay_64_13 : fast64.test 13 := by decide +kernel
theorem stay_64_14 : fast64.test 14 := by decide +kernel
theorem stay_64_15 : fast64.test 15 := by decide +kernel
theorem stay_64_16 : fast64.test 16 := by decide +kernel
theorem stay_64_17 : fast64.test 17 := by decide +kernel
theorem stay_64_18 : fast64.test 18 := by decide +kernel
theorem stay_64_19 : fast64.test 19 := by decide +kernel
theorem stay_64_20 : fast64.test 20 := by decide +kernel
theorem stay_64_21 : fast64.test 21 := by decide +kernel

theorem checked64 : Certified caps64 := by
  refine ⟨lines64,idle64,vectors64,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps64.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_64_8,tag_64_9,tag_64_10,tag_64_11,tag_64_12,tag_64_13,tag_64_14,
      tag_64_15,tag_64_16,tag_64_17,tag_64_18,tag_64_19,tag_64_20,tag_64_21,by simp⟩
  · apply checkStay table64
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast64.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_64_8,stay_64_9,stay_64_10,stay_64_11,stay_64_12,stay_64_13,stay_64_14,
      stay_64_15,stay_64_16,stay_64_17,stay_64_18,stay_64_19,stay_64_20,stay_64_21,by simp⟩

#print axioms checked64
end Erdos151.Cap21.Limit.StepThree
