import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle18 : plan18.idleLine := by decide +kernel
theorem lines18 : caps18.side := by decide +kernel
theorem vectors18 : plan18.vectors := by decide +kernel
theorem table18 : fast18.checked := by decide +kernel

theorem tag_18_8 : caps18.tagTest 8 := by decide +kernel
theorem tag_18_9 : caps18.tagTest 9 := by decide +kernel
theorem tag_18_10 : caps18.tagTest 10 := by decide +kernel
theorem tag_18_11 : caps18.tagTest 11 := by decide +kernel
theorem tag_18_12 : caps18.tagTest 12 := by decide +kernel
theorem tag_18_13 : caps18.tagTest 13 := by decide +kernel
theorem tag_18_14 : caps18.tagTest 14 := by decide +kernel
theorem tag_18_15 : caps18.tagTest 15 := by decide +kernel
theorem tag_18_16 : caps18.tagTest 16 := by decide +kernel
theorem tag_18_17 : caps18.tagTest 17 := by decide +kernel
theorem tag_18_18 : caps18.tagTest 18 := by decide +kernel
theorem tag_18_19 : caps18.tagTest 19 := by decide +kernel
theorem tag_18_20 : caps18.tagTest 20 := by decide +kernel
theorem tag_18_21 : caps18.tagTest 21 := by decide +kernel
theorem stay_18_8 : fast18.test 8 := by decide +kernel
theorem stay_18_9 : fast18.test 9 := by decide +kernel
theorem stay_18_10 : fast18.test 10 := by decide +kernel
theorem stay_18_11 : fast18.test 11 := by decide +kernel
theorem stay_18_12 : fast18.test 12 := by decide +kernel
theorem stay_18_13 : fast18.test 13 := by decide +kernel
theorem stay_18_14 : fast18.test 14 := by decide +kernel
theorem stay_18_15 : fast18.test 15 := by decide +kernel
theorem stay_18_16 : fast18.test 16 := by decide +kernel
theorem stay_18_17 : fast18.test 17 := by decide +kernel
theorem stay_18_18 : fast18.test 18 := by decide +kernel
theorem stay_18_19 : fast18.test 19 := by decide +kernel
theorem stay_18_20 : fast18.test 20 := by decide +kernel
theorem stay_18_21 : fast18.test 21 := by decide +kernel

theorem checked18 : Certified caps18 := by
  refine ⟨lines18,idle18,vectors18,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps18.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_18_8,tag_18_9,tag_18_10,tag_18_11,tag_18_12,tag_18_13,tag_18_14,
      tag_18_15,tag_18_16,tag_18_17,tag_18_18,tag_18_19,tag_18_20,tag_18_21,by simp⟩
  · apply checkStay table18
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast18.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_18_8,stay_18_9,stay_18_10,stay_18_11,stay_18_12,stay_18_13,stay_18_14,
      stay_18_15,stay_18_16,stay_18_17,stay_18_18,stay_18_19,stay_18_20,stay_18_21,by simp⟩

#print axioms checked18
end Erdos151.Cap21.Limit.StepThree
