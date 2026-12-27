import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle11 : plan11.idleLine := by decide +kernel
theorem lines11 : caps11.side := by decide +kernel
theorem vectors11 : plan11.vectors := by decide +kernel
theorem table11 : fast11.checked := by decide +kernel

theorem tag_11_8 : caps11.tagTest 8 := by decide +kernel
theorem tag_11_9 : caps11.tagTest 9 := by decide +kernel
theorem tag_11_10 : caps11.tagTest 10 := by decide +kernel
theorem tag_11_11 : caps11.tagTest 11 := by decide +kernel
theorem tag_11_12 : caps11.tagTest 12 := by decide +kernel
theorem tag_11_13 : caps11.tagTest 13 := by decide +kernel
theorem tag_11_14 : caps11.tagTest 14 := by decide +kernel
theorem tag_11_15 : caps11.tagTest 15 := by decide +kernel
theorem tag_11_16 : caps11.tagTest 16 := by decide +kernel
theorem tag_11_17 : caps11.tagTest 17 := by decide +kernel
theorem tag_11_18 : caps11.tagTest 18 := by decide +kernel
theorem tag_11_19 : caps11.tagTest 19 := by decide +kernel
theorem tag_11_20 : caps11.tagTest 20 := by decide +kernel
theorem tag_11_21 : caps11.tagTest 21 := by decide +kernel
theorem stay_11_8 : fast11.test 8 := by decide +kernel
theorem stay_11_9 : fast11.test 9 := by decide +kernel
theorem stay_11_10 : fast11.test 10 := by decide +kernel
theorem stay_11_11 : fast11.test 11 := by decide +kernel
theorem stay_11_12 : fast11.test 12 := by decide +kernel
theorem stay_11_13 : fast11.test 13 := by decide +kernel
theorem stay_11_14 : fast11.test 14 := by decide +kernel
theorem stay_11_15 : fast11.test 15 := by decide +kernel
theorem stay_11_16 : fast11.test 16 := by decide +kernel
theorem stay_11_17 : fast11.test 17 := by decide +kernel
theorem stay_11_18 : fast11.test 18 := by decide +kernel
theorem stay_11_19 : fast11.test 19 := by decide +kernel
theorem stay_11_20 : fast11.test 20 := by decide +kernel
theorem stay_11_21 : fast11.test 21 := by decide +kernel

theorem checked11 : Certified caps11 := by
  refine ⟨lines11,idle11,vectors11,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps11.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_11_8,tag_11_9,tag_11_10,tag_11_11,tag_11_12,tag_11_13,tag_11_14,
      tag_11_15,tag_11_16,tag_11_17,tag_11_18,tag_11_19,tag_11_20,tag_11_21,by simp⟩
  · apply checkStay table11
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast11.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_11_8,stay_11_9,stay_11_10,stay_11_11,stay_11_12,stay_11_13,stay_11_14,
      stay_11_15,stay_11_16,stay_11_17,stay_11_18,stay_11_19,stay_11_20,stay_11_21,by simp⟩

#print axioms checked11
end Erdos151.Cap21.Limit.StepThree
