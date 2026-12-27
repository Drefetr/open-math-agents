import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle20 : plan20.idleLine := by decide +kernel
theorem lines20 : caps20.side := by decide +kernel
theorem vectors20 : plan20.vectors := by decide +kernel
theorem table20 : fast20.checked := by decide +kernel

theorem tag_20_8 : caps20.tagTest 8 := by decide +kernel
theorem tag_20_9 : caps20.tagTest 9 := by decide +kernel
theorem tag_20_10 : caps20.tagTest 10 := by decide +kernel
theorem tag_20_11 : caps20.tagTest 11 := by decide +kernel
theorem tag_20_12 : caps20.tagTest 12 := by decide +kernel
theorem tag_20_13 : caps20.tagTest 13 := by decide +kernel
theorem tag_20_14 : caps20.tagTest 14 := by decide +kernel
theorem tag_20_15 : caps20.tagTest 15 := by decide +kernel
theorem tag_20_16 : caps20.tagTest 16 := by decide +kernel
theorem tag_20_17 : caps20.tagTest 17 := by decide +kernel
theorem tag_20_18 : caps20.tagTest 18 := by decide +kernel
theorem tag_20_19 : caps20.tagTest 19 := by decide +kernel
theorem tag_20_20 : caps20.tagTest 20 := by decide +kernel
theorem tag_20_21 : caps20.tagTest 21 := by decide +kernel
theorem stay_20_8 : fast20.test 8 := by decide +kernel
theorem stay_20_9 : fast20.test 9 := by decide +kernel
theorem stay_20_10 : fast20.test 10 := by decide +kernel
theorem stay_20_11 : fast20.test 11 := by decide +kernel
theorem stay_20_12 : fast20.test 12 := by decide +kernel
theorem stay_20_13 : fast20.test 13 := by decide +kernel
theorem stay_20_14 : fast20.test 14 := by decide +kernel
theorem stay_20_15 : fast20.test 15 := by decide +kernel
theorem stay_20_16 : fast20.test 16 := by decide +kernel
theorem stay_20_17 : fast20.test 17 := by decide +kernel
theorem stay_20_18 : fast20.test 18 := by decide +kernel
theorem stay_20_19 : fast20.test 19 := by decide +kernel
theorem stay_20_20 : fast20.test 20 := by decide +kernel
theorem stay_20_21 : fast20.test 21 := by decide +kernel

theorem checked20 : Certified caps20 := by
  refine ⟨lines20,idle20,vectors20,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps20.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_20_8,tag_20_9,tag_20_10,tag_20_11,tag_20_12,tag_20_13,tag_20_14,
      tag_20_15,tag_20_16,tag_20_17,tag_20_18,tag_20_19,tag_20_20,tag_20_21,by simp⟩
  · apply checkStay table20
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast20.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_20_8,stay_20_9,stay_20_10,stay_20_11,stay_20_12,stay_20_13,stay_20_14,
      stay_20_15,stay_20_16,stay_20_17,stay_20_18,stay_20_19,stay_20_20,stay_20_21,by simp⟩

#print axioms checked20
end Erdos151.Cap21.Limit.StepThree
