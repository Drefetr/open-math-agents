import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle38 : plan38.idleLine := by decide +kernel
theorem lines38 : caps38.side := by decide +kernel
theorem vectors38 : plan38.vectors := by decide +kernel
theorem table38 : fast38.checked := by decide +kernel

theorem tag_38_8 : caps38.tagTest 8 := by decide +kernel
theorem tag_38_9 : caps38.tagTest 9 := by decide +kernel
theorem tag_38_10 : caps38.tagTest 10 := by decide +kernel
theorem tag_38_11 : caps38.tagTest 11 := by decide +kernel
theorem tag_38_12 : caps38.tagTest 12 := by decide +kernel
theorem tag_38_13 : caps38.tagTest 13 := by decide +kernel
theorem tag_38_14 : caps38.tagTest 14 := by decide +kernel
theorem tag_38_15 : caps38.tagTest 15 := by decide +kernel
theorem tag_38_16 : caps38.tagTest 16 := by decide +kernel
theorem tag_38_17 : caps38.tagTest 17 := by decide +kernel
theorem tag_38_18 : caps38.tagTest 18 := by decide +kernel
theorem tag_38_19 : caps38.tagTest 19 := by decide +kernel
theorem tag_38_20 : caps38.tagTest 20 := by decide +kernel
theorem tag_38_21 : caps38.tagTest 21 := by decide +kernel
theorem stay_38_8 : fast38.test 8 := by decide +kernel
theorem stay_38_9 : fast38.test 9 := by decide +kernel
theorem stay_38_10 : fast38.test 10 := by decide +kernel
theorem stay_38_11 : fast38.test 11 := by decide +kernel
theorem stay_38_12 : fast38.test 12 := by decide +kernel
theorem stay_38_13 : fast38.test 13 := by decide +kernel
theorem stay_38_14 : fast38.test 14 := by decide +kernel
theorem stay_38_15 : fast38.test 15 := by decide +kernel
theorem stay_38_16 : fast38.test 16 := by decide +kernel
theorem stay_38_17 : fast38.test 17 := by decide +kernel
theorem stay_38_18 : fast38.test 18 := by decide +kernel
theorem stay_38_19 : fast38.test 19 := by decide +kernel
theorem stay_38_20 : fast38.test 20 := by decide +kernel
theorem stay_38_21 : fast38.test 21 := by decide +kernel

theorem checked38 : Certified caps38 := by
  refine ⟨lines38,idle38,vectors38,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps38.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_38_8,tag_38_9,tag_38_10,tag_38_11,tag_38_12,tag_38_13,tag_38_14,
      tag_38_15,tag_38_16,tag_38_17,tag_38_18,tag_38_19,tag_38_20,tag_38_21,by simp⟩
  · apply checkStay table38
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast38.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_38_8,stay_38_9,stay_38_10,stay_38_11,stay_38_12,stay_38_13,stay_38_14,
      stay_38_15,stay_38_16,stay_38_17,stay_38_18,stay_38_19,stay_38_20,stay_38_21,by simp⟩

#print axioms checked38
end Erdos151.Cap21.Limit.StepThree
