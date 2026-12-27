import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle63 : plan63.idleLine := by decide +kernel
theorem lines63 : caps63.side := by decide +kernel
theorem vectors63 : plan63.vectors := by decide +kernel
theorem table63 : fast63.checked := by decide +kernel

theorem tag_63_8 : caps63.tagTest 8 := by decide +kernel
theorem tag_63_9 : caps63.tagTest 9 := by decide +kernel
theorem tag_63_10 : caps63.tagTest 10 := by decide +kernel
theorem tag_63_11 : caps63.tagTest 11 := by decide +kernel
theorem tag_63_12 : caps63.tagTest 12 := by decide +kernel
theorem tag_63_13 : caps63.tagTest 13 := by decide +kernel
theorem tag_63_14 : caps63.tagTest 14 := by decide +kernel
theorem tag_63_15 : caps63.tagTest 15 := by decide +kernel
theorem tag_63_16 : caps63.tagTest 16 := by decide +kernel
theorem tag_63_17 : caps63.tagTest 17 := by decide +kernel
theorem tag_63_18 : caps63.tagTest 18 := by decide +kernel
theorem tag_63_19 : caps63.tagTest 19 := by decide +kernel
theorem tag_63_20 : caps63.tagTest 20 := by decide +kernel
theorem tag_63_21 : caps63.tagTest 21 := by decide +kernel
theorem stay_63_8 : fast63.test 8 := by decide +kernel
theorem stay_63_9 : fast63.test 9 := by decide +kernel
theorem stay_63_10 : fast63.test 10 := by decide +kernel
theorem stay_63_11 : fast63.test 11 := by decide +kernel
theorem stay_63_12 : fast63.test 12 := by decide +kernel
theorem stay_63_13 : fast63.test 13 := by decide +kernel
theorem stay_63_14 : fast63.test 14 := by decide +kernel
theorem stay_63_15 : fast63.test 15 := by decide +kernel
theorem stay_63_16 : fast63.test 16 := by decide +kernel
theorem stay_63_17 : fast63.test 17 := by decide +kernel
theorem stay_63_18 : fast63.test 18 := by decide +kernel
theorem stay_63_19 : fast63.test 19 := by decide +kernel
theorem stay_63_20 : fast63.test 20 := by decide +kernel
theorem stay_63_21 : fast63.test 21 := by decide +kernel

theorem checked63 : Certified caps63 := by
  refine ⟨lines63,idle63,vectors63,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps63.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_63_8,tag_63_9,tag_63_10,tag_63_11,tag_63_12,tag_63_13,tag_63_14,
      tag_63_15,tag_63_16,tag_63_17,tag_63_18,tag_63_19,tag_63_20,tag_63_21,by simp⟩
  · apply checkStay table63
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast63.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_63_8,stay_63_9,stay_63_10,stay_63_11,stay_63_12,stay_63_13,stay_63_14,
      stay_63_15,stay_63_16,stay_63_17,stay_63_18,stay_63_19,stay_63_20,stay_63_21,by simp⟩

#print axioms checked63
end Erdos151.Cap21.Limit.StepThree
