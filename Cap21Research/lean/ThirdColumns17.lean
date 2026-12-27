import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle17 : plan17.idleLine := by decide +kernel
theorem lines17 : caps17.side := by decide +kernel
theorem vectors17 : plan17.vectors := by decide +kernel
theorem table17 : fast17.checked := by decide +kernel

theorem tag_17_8 : caps17.tagTest 8 := by decide +kernel
theorem tag_17_9 : caps17.tagTest 9 := by decide +kernel
theorem tag_17_10 : caps17.tagTest 10 := by decide +kernel
theorem tag_17_11 : caps17.tagTest 11 := by decide +kernel
theorem tag_17_12 : caps17.tagTest 12 := by decide +kernel
theorem tag_17_13 : caps17.tagTest 13 := by decide +kernel
theorem tag_17_14 : caps17.tagTest 14 := by decide +kernel
theorem tag_17_15 : caps17.tagTest 15 := by decide +kernel
theorem tag_17_16 : caps17.tagTest 16 := by decide +kernel
theorem tag_17_17 : caps17.tagTest 17 := by decide +kernel
theorem tag_17_18 : caps17.tagTest 18 := by decide +kernel
theorem tag_17_19 : caps17.tagTest 19 := by decide +kernel
theorem tag_17_20 : caps17.tagTest 20 := by decide +kernel
theorem tag_17_21 : caps17.tagTest 21 := by decide +kernel
theorem stay_17_8 : fast17.test 8 := by decide +kernel
theorem stay_17_9 : fast17.test 9 := by decide +kernel
theorem stay_17_10 : fast17.test 10 := by decide +kernel
theorem stay_17_11 : fast17.test 11 := by decide +kernel
theorem stay_17_12 : fast17.test 12 := by decide +kernel
theorem stay_17_13 : fast17.test 13 := by decide +kernel
theorem stay_17_14 : fast17.test 14 := by decide +kernel
theorem stay_17_15 : fast17.test 15 := by decide +kernel
theorem stay_17_16 : fast17.test 16 := by decide +kernel
theorem stay_17_17 : fast17.test 17 := by decide +kernel
theorem stay_17_18 : fast17.test 18 := by decide +kernel
theorem stay_17_19 : fast17.test 19 := by decide +kernel
theorem stay_17_20 : fast17.test 20 := by decide +kernel
theorem stay_17_21 : fast17.test 21 := by decide +kernel

theorem checked17 : Certified caps17 := by
  refine ⟨lines17,idle17,vectors17,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps17.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_17_8,tag_17_9,tag_17_10,tag_17_11,tag_17_12,tag_17_13,tag_17_14,
      tag_17_15,tag_17_16,tag_17_17,tag_17_18,tag_17_19,tag_17_20,tag_17_21,by simp⟩
  · apply checkStay table17
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast17.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_17_8,stay_17_9,stay_17_10,stay_17_11,stay_17_12,stay_17_13,stay_17_14,
      stay_17_15,stay_17_16,stay_17_17,stay_17_18,stay_17_19,stay_17_20,stay_17_21,by simp⟩

#print axioms checked17
end Erdos151.Cap21.Limit.StepThree
