import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle7 : plan7.idleLine := by decide +kernel
theorem lines7 : caps7.side := by decide +kernel
theorem vectors7 : plan7.vectors := by decide +kernel
theorem table7 : fast7.checked := by decide +kernel

theorem tag_7_8 : caps7.tagTest 8 := by decide +kernel
theorem tag_7_9 : caps7.tagTest 9 := by decide +kernel
theorem tag_7_10 : caps7.tagTest 10 := by decide +kernel
theorem tag_7_11 : caps7.tagTest 11 := by decide +kernel
theorem tag_7_12 : caps7.tagTest 12 := by decide +kernel
theorem tag_7_13 : caps7.tagTest 13 := by decide +kernel
theorem tag_7_14 : caps7.tagTest 14 := by decide +kernel
theorem tag_7_15 : caps7.tagTest 15 := by decide +kernel
theorem tag_7_16 : caps7.tagTest 16 := by decide +kernel
theorem tag_7_17 : caps7.tagTest 17 := by decide +kernel
theorem tag_7_18 : caps7.tagTest 18 := by decide +kernel
theorem tag_7_19 : caps7.tagTest 19 := by decide +kernel
theorem tag_7_20 : caps7.tagTest 20 := by decide +kernel
theorem tag_7_21 : caps7.tagTest 21 := by decide +kernel
theorem stay_7_8 : fast7.test 8 := by decide +kernel
theorem stay_7_9 : fast7.test 9 := by decide +kernel
theorem stay_7_10 : fast7.test 10 := by decide +kernel
theorem stay_7_11 : fast7.test 11 := by decide +kernel
theorem stay_7_12 : fast7.test 12 := by decide +kernel
theorem stay_7_13 : fast7.test 13 := by decide +kernel
theorem stay_7_14 : fast7.test 14 := by decide +kernel
theorem stay_7_15 : fast7.test 15 := by decide +kernel
theorem stay_7_16 : fast7.test 16 := by decide +kernel
theorem stay_7_17 : fast7.test 17 := by decide +kernel
theorem stay_7_18 : fast7.test 18 := by decide +kernel
theorem stay_7_19 : fast7.test 19 := by decide +kernel
theorem stay_7_20 : fast7.test 20 := by decide +kernel
theorem stay_7_21 : fast7.test 21 := by decide +kernel

theorem checked7 : Certified caps7 := by
  refine ⟨lines7,idle7,vectors7,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps7.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_7_8,tag_7_9,tag_7_10,tag_7_11,tag_7_12,tag_7_13,tag_7_14,
      tag_7_15,tag_7_16,tag_7_17,tag_7_18,tag_7_19,tag_7_20,tag_7_21,by simp⟩
  · apply checkStay table7
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast7.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_7_8,stay_7_9,stay_7_10,stay_7_11,stay_7_12,stay_7_13,stay_7_14,
      stay_7_15,stay_7_16,stay_7_17,stay_7_18,stay_7_19,stay_7_20,stay_7_21,by simp⟩

#print axioms checked7
end Erdos151.Cap21.Limit.StepThree
