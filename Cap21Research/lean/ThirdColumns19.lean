import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle19 : plan19.idleLine := by decide +kernel
theorem lines19 : caps19.side := by decide +kernel
theorem vectors19 : plan19.vectors := by decide +kernel
theorem table19 : fast19.checked := by decide +kernel

theorem tag_19_8 : caps19.tagTest 8 := by decide +kernel
theorem tag_19_9 : caps19.tagTest 9 := by decide +kernel
theorem tag_19_10 : caps19.tagTest 10 := by decide +kernel
theorem tag_19_11 : caps19.tagTest 11 := by decide +kernel
theorem tag_19_12 : caps19.tagTest 12 := by decide +kernel
theorem tag_19_13 : caps19.tagTest 13 := by decide +kernel
theorem tag_19_14 : caps19.tagTest 14 := by decide +kernel
theorem tag_19_15 : caps19.tagTest 15 := by decide +kernel
theorem tag_19_16 : caps19.tagTest 16 := by decide +kernel
theorem tag_19_17 : caps19.tagTest 17 := by decide +kernel
theorem tag_19_18 : caps19.tagTest 18 := by decide +kernel
theorem tag_19_19 : caps19.tagTest 19 := by decide +kernel
theorem tag_19_20 : caps19.tagTest 20 := by decide +kernel
theorem tag_19_21 : caps19.tagTest 21 := by decide +kernel
theorem stay_19_8 : fast19.test 8 := by decide +kernel
theorem stay_19_9 : fast19.test 9 := by decide +kernel
theorem stay_19_10 : fast19.test 10 := by decide +kernel
theorem stay_19_11 : fast19.test 11 := by decide +kernel
theorem stay_19_12 : fast19.test 12 := by decide +kernel
theorem stay_19_13 : fast19.test 13 := by decide +kernel
theorem stay_19_14 : fast19.test 14 := by decide +kernel
theorem stay_19_15 : fast19.test 15 := by decide +kernel
theorem stay_19_16 : fast19.test 16 := by decide +kernel
theorem stay_19_17 : fast19.test 17 := by decide +kernel
theorem stay_19_18 : fast19.test 18 := by decide +kernel
theorem stay_19_19 : fast19.test 19 := by decide +kernel
theorem stay_19_20 : fast19.test 20 := by decide +kernel
theorem stay_19_21 : fast19.test 21 := by decide +kernel

theorem checked19 : Certified caps19 := by
  refine ⟨lines19,idle19,vectors19,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps19.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_19_8,tag_19_9,tag_19_10,tag_19_11,tag_19_12,tag_19_13,tag_19_14,
      tag_19_15,tag_19_16,tag_19_17,tag_19_18,tag_19_19,tag_19_20,tag_19_21,by simp⟩
  · apply checkStay table19
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast19.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_19_8,stay_19_9,stay_19_10,stay_19_11,stay_19_12,stay_19_13,stay_19_14,
      stay_19_15,stay_19_16,stay_19_17,stay_19_18,stay_19_19,stay_19_20,stay_19_21,by simp⟩

#print axioms checked19
end Erdos151.Cap21.Limit.StepThree
