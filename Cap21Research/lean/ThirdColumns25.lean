import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle25 : plan25.idleLine := by decide +kernel
theorem lines25 : caps25.side := by decide +kernel
theorem vectors25 : plan25.vectors := by decide +kernel
theorem table25 : fast25.checked := by decide +kernel

theorem tag_25_8 : caps25.tagTest 8 := by decide +kernel
theorem tag_25_9 : caps25.tagTest 9 := by decide +kernel
theorem tag_25_10 : caps25.tagTest 10 := by decide +kernel
theorem tag_25_11 : caps25.tagTest 11 := by decide +kernel
theorem tag_25_12 : caps25.tagTest 12 := by decide +kernel
theorem tag_25_13 : caps25.tagTest 13 := by decide +kernel
theorem tag_25_14 : caps25.tagTest 14 := by decide +kernel
theorem tag_25_15 : caps25.tagTest 15 := by decide +kernel
theorem tag_25_16 : caps25.tagTest 16 := by decide +kernel
theorem tag_25_17 : caps25.tagTest 17 := by decide +kernel
theorem tag_25_18 : caps25.tagTest 18 := by decide +kernel
theorem tag_25_19 : caps25.tagTest 19 := by decide +kernel
theorem tag_25_20 : caps25.tagTest 20 := by decide +kernel
theorem tag_25_21 : caps25.tagTest 21 := by decide +kernel
theorem stay_25_8 : fast25.test 8 := by decide +kernel
theorem stay_25_9 : fast25.test 9 := by decide +kernel
theorem stay_25_10 : fast25.test 10 := by decide +kernel
theorem stay_25_11 : fast25.test 11 := by decide +kernel
theorem stay_25_12 : fast25.test 12 := by decide +kernel
theorem stay_25_13 : fast25.test 13 := by decide +kernel
theorem stay_25_14 : fast25.test 14 := by decide +kernel
theorem stay_25_15 : fast25.test 15 := by decide +kernel
theorem stay_25_16 : fast25.test 16 := by decide +kernel
theorem stay_25_17 : fast25.test 17 := by decide +kernel
theorem stay_25_18 : fast25.test 18 := by decide +kernel
theorem stay_25_19 : fast25.test 19 := by decide +kernel
theorem stay_25_20 : fast25.test 20 := by decide +kernel
theorem stay_25_21 : fast25.test 21 := by decide +kernel

theorem checked25 : Certified caps25 := by
  refine ⟨lines25,idle25,vectors25,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps25.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_25_8,tag_25_9,tag_25_10,tag_25_11,tag_25_12,tag_25_13,tag_25_14,
      tag_25_15,tag_25_16,tag_25_17,tag_25_18,tag_25_19,tag_25_20,tag_25_21,by simp⟩
  · apply checkStay table25
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast25.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_25_8,stay_25_9,stay_25_10,stay_25_11,stay_25_12,stay_25_13,stay_25_14,
      stay_25_15,stay_25_16,stay_25_17,stay_25_18,stay_25_19,stay_25_20,stay_25_21,by simp⟩

#print axioms checked25
end Erdos151.Cap21.Limit.StepThree
