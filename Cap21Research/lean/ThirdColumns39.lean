import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle39 : plan39.idleLine := by decide +kernel
theorem lines39 : caps39.side := by decide +kernel
theorem vectors39 : plan39.vectors := by decide +kernel
theorem table39 : fast39.checked := by decide +kernel

theorem tag_39_8 : caps39.tagTest 8 := by decide +kernel
theorem tag_39_9 : caps39.tagTest 9 := by decide +kernel
theorem tag_39_10 : caps39.tagTest 10 := by decide +kernel
theorem tag_39_11 : caps39.tagTest 11 := by decide +kernel
theorem tag_39_12 : caps39.tagTest 12 := by decide +kernel
theorem tag_39_13 : caps39.tagTest 13 := by decide +kernel
theorem tag_39_14 : caps39.tagTest 14 := by decide +kernel
theorem tag_39_15 : caps39.tagTest 15 := by decide +kernel
theorem tag_39_16 : caps39.tagTest 16 := by decide +kernel
theorem tag_39_17 : caps39.tagTest 17 := by decide +kernel
theorem tag_39_18 : caps39.tagTest 18 := by decide +kernel
theorem tag_39_19 : caps39.tagTest 19 := by decide +kernel
theorem tag_39_20 : caps39.tagTest 20 := by decide +kernel
theorem tag_39_21 : caps39.tagTest 21 := by decide +kernel
theorem stay_39_8 : fast39.test 8 := by decide +kernel
theorem stay_39_9 : fast39.test 9 := by decide +kernel
theorem stay_39_10 : fast39.test 10 := by decide +kernel
theorem stay_39_11 : fast39.test 11 := by decide +kernel
theorem stay_39_12 : fast39.test 12 := by decide +kernel
theorem stay_39_13 : fast39.test 13 := by decide +kernel
theorem stay_39_14 : fast39.test 14 := by decide +kernel
theorem stay_39_15 : fast39.test 15 := by decide +kernel
theorem stay_39_16 : fast39.test 16 := by decide +kernel
theorem stay_39_17 : fast39.test 17 := by decide +kernel
theorem stay_39_18 : fast39.test 18 := by decide +kernel
theorem stay_39_19 : fast39.test 19 := by decide +kernel
theorem stay_39_20 : fast39.test 20 := by decide +kernel
theorem stay_39_21 : fast39.test 21 := by decide +kernel

theorem checked39 : Certified caps39 := by
  refine ⟨lines39,idle39,vectors39,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps39.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_39_8,tag_39_9,tag_39_10,tag_39_11,tag_39_12,tag_39_13,tag_39_14,
      tag_39_15,tag_39_16,tag_39_17,tag_39_18,tag_39_19,tag_39_20,tag_39_21,by simp⟩
  · apply checkStay table39
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast39.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_39_8,stay_39_9,stay_39_10,stay_39_11,stay_39_12,stay_39_13,stay_39_14,
      stay_39_15,stay_39_16,stay_39_17,stay_39_18,stay_39_19,stay_39_20,stay_39_21,by simp⟩

#print axioms checked39
end Erdos151.Cap21.Limit.StepThree
