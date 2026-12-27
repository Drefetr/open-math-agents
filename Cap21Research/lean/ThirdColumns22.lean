import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle22 : plan22.idleLine := by decide +kernel
theorem lines22 : caps22.side := by decide +kernel
theorem vectors22 : plan22.vectors := by decide +kernel
theorem table22 : fast22.checked := by decide +kernel

theorem tag_22_8 : caps22.tagTest 8 := by decide +kernel
theorem tag_22_9 : caps22.tagTest 9 := by decide +kernel
theorem tag_22_10 : caps22.tagTest 10 := by decide +kernel
theorem tag_22_11 : caps22.tagTest 11 := by decide +kernel
theorem tag_22_12 : caps22.tagTest 12 := by decide +kernel
theorem tag_22_13 : caps22.tagTest 13 := by decide +kernel
theorem tag_22_14 : caps22.tagTest 14 := by decide +kernel
theorem tag_22_15 : caps22.tagTest 15 := by decide +kernel
theorem tag_22_16 : caps22.tagTest 16 := by decide +kernel
theorem tag_22_17 : caps22.tagTest 17 := by decide +kernel
theorem tag_22_18 : caps22.tagTest 18 := by decide +kernel
theorem tag_22_19 : caps22.tagTest 19 := by decide +kernel
theorem tag_22_20 : caps22.tagTest 20 := by decide +kernel
theorem tag_22_21 : caps22.tagTest 21 := by decide +kernel
theorem stay_22_8 : fast22.test 8 := by decide +kernel
theorem stay_22_9 : fast22.test 9 := by decide +kernel
theorem stay_22_10 : fast22.test 10 := by decide +kernel
theorem stay_22_11 : fast22.test 11 := by decide +kernel
theorem stay_22_12 : fast22.test 12 := by decide +kernel
theorem stay_22_13 : fast22.test 13 := by decide +kernel
theorem stay_22_14 : fast22.test 14 := by decide +kernel
theorem stay_22_15 : fast22.test 15 := by decide +kernel
theorem stay_22_16 : fast22.test 16 := by decide +kernel
theorem stay_22_17 : fast22.test 17 := by decide +kernel
theorem stay_22_18 : fast22.test 18 := by decide +kernel
theorem stay_22_19 : fast22.test 19 := by decide +kernel
theorem stay_22_20 : fast22.test 20 := by decide +kernel
theorem stay_22_21 : fast22.test 21 := by decide +kernel

theorem checked22 : Certified caps22 := by
  refine ⟨lines22,idle22,vectors22,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps22.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_22_8,tag_22_9,tag_22_10,tag_22_11,tag_22_12,tag_22_13,tag_22_14,
      tag_22_15,tag_22_16,tag_22_17,tag_22_18,tag_22_19,tag_22_20,tag_22_21,by simp⟩
  · apply checkStay table22
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast22.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_22_8,stay_22_9,stay_22_10,stay_22_11,stay_22_12,stay_22_13,stay_22_14,
      stay_22_15,stay_22_16,stay_22_17,stay_22_18,stay_22_19,stay_22_20,stay_22_21,by simp⟩

#print axioms checked22
end Erdos151.Cap21.Limit.StepThree
