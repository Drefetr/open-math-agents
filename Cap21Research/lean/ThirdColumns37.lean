import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle37 : plan37.idleLine := by decide +kernel
theorem lines37 : caps37.side := by decide +kernel
theorem vectors37 : plan37.vectors := by decide +kernel
theorem table37 : fast37.checked := by decide +kernel

theorem tag_37_8 : caps37.tagTest 8 := by decide +kernel
theorem tag_37_9 : caps37.tagTest 9 := by decide +kernel
theorem tag_37_10 : caps37.tagTest 10 := by decide +kernel
theorem tag_37_11 : caps37.tagTest 11 := by decide +kernel
theorem tag_37_12 : caps37.tagTest 12 := by decide +kernel
theorem tag_37_13 : caps37.tagTest 13 := by decide +kernel
theorem tag_37_14 : caps37.tagTest 14 := by decide +kernel
theorem tag_37_15 : caps37.tagTest 15 := by decide +kernel
theorem tag_37_16 : caps37.tagTest 16 := by decide +kernel
theorem tag_37_17 : caps37.tagTest 17 := by decide +kernel
theorem tag_37_18 : caps37.tagTest 18 := by decide +kernel
theorem tag_37_19 : caps37.tagTest 19 := by decide +kernel
theorem tag_37_20 : caps37.tagTest 20 := by decide +kernel
theorem tag_37_21 : caps37.tagTest 21 := by decide +kernel
theorem stay_37_8 : fast37.test 8 := by decide +kernel
theorem stay_37_9 : fast37.test 9 := by decide +kernel
theorem stay_37_10 : fast37.test 10 := by decide +kernel
theorem stay_37_11 : fast37.test 11 := by decide +kernel
theorem stay_37_12 : fast37.test 12 := by decide +kernel
theorem stay_37_13 : fast37.test 13 := by decide +kernel
theorem stay_37_14 : fast37.test 14 := by decide +kernel
theorem stay_37_15 : fast37.test 15 := by decide +kernel
theorem stay_37_16 : fast37.test 16 := by decide +kernel
theorem stay_37_17 : fast37.test 17 := by decide +kernel
theorem stay_37_18 : fast37.test 18 := by decide +kernel
theorem stay_37_19 : fast37.test 19 := by decide +kernel
theorem stay_37_20 : fast37.test 20 := by decide +kernel
theorem stay_37_21 : fast37.test 21 := by decide +kernel

theorem checked37 : Certified caps37 := by
  refine ⟨lines37,idle37,vectors37,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps37.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_37_8,tag_37_9,tag_37_10,tag_37_11,tag_37_12,tag_37_13,tag_37_14,
      tag_37_15,tag_37_16,tag_37_17,tag_37_18,tag_37_19,tag_37_20,tag_37_21,by simp⟩
  · apply checkStay table37
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast37.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_37_8,stay_37_9,stay_37_10,stay_37_11,stay_37_12,stay_37_13,stay_37_14,
      stay_37_15,stay_37_16,stay_37_17,stay_37_18,stay_37_19,stay_37_20,stay_37_21,by simp⟩

#print axioms checked37
end Erdos151.Cap21.Limit.StepThree
