import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle60 : plan60.idleLine := by decide +kernel
theorem lines60 : caps60.side := by decide +kernel
theorem vectors60 : plan60.vectors := by decide +kernel
theorem table60 : fast60.checked := by decide +kernel

theorem tag_60_8 : caps60.tagTest 8 := by decide +kernel
theorem tag_60_9 : caps60.tagTest 9 := by decide +kernel
theorem tag_60_10 : caps60.tagTest 10 := by decide +kernel
theorem tag_60_11 : caps60.tagTest 11 := by decide +kernel
theorem tag_60_12 : caps60.tagTest 12 := by decide +kernel
theorem tag_60_13 : caps60.tagTest 13 := by decide +kernel
theorem tag_60_14 : caps60.tagTest 14 := by decide +kernel
theorem tag_60_15 : caps60.tagTest 15 := by decide +kernel
theorem tag_60_16 : caps60.tagTest 16 := by decide +kernel
theorem tag_60_17 : caps60.tagTest 17 := by decide +kernel
theorem tag_60_18 : caps60.tagTest 18 := by decide +kernel
theorem tag_60_19 : caps60.tagTest 19 := by decide +kernel
theorem tag_60_20 : caps60.tagTest 20 := by decide +kernel
theorem tag_60_21 : caps60.tagTest 21 := by decide +kernel
theorem stay_60_8 : fast60.test 8 := by decide +kernel
theorem stay_60_9 : fast60.test 9 := by decide +kernel
theorem stay_60_10 : fast60.test 10 := by decide +kernel
theorem stay_60_11 : fast60.test 11 := by decide +kernel
theorem stay_60_12 : fast60.test 12 := by decide +kernel
theorem stay_60_13 : fast60.test 13 := by decide +kernel
theorem stay_60_14 : fast60.test 14 := by decide +kernel
theorem stay_60_15 : fast60.test 15 := by decide +kernel
theorem stay_60_16 : fast60.test 16 := by decide +kernel
theorem stay_60_17 : fast60.test 17 := by decide +kernel
theorem stay_60_18 : fast60.test 18 := by decide +kernel
theorem stay_60_19 : fast60.test 19 := by decide +kernel
theorem stay_60_20 : fast60.test 20 := by decide +kernel
theorem stay_60_21 : fast60.test 21 := by decide +kernel

theorem checked60 : Certified caps60 := by
  refine ⟨lines60,idle60,vectors60,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps60.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_60_8,tag_60_9,tag_60_10,tag_60_11,tag_60_12,tag_60_13,tag_60_14,
      tag_60_15,tag_60_16,tag_60_17,tag_60_18,tag_60_19,tag_60_20,tag_60_21,by simp⟩
  · apply checkStay table60
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast60.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_60_8,stay_60_9,stay_60_10,stay_60_11,stay_60_12,stay_60_13,stay_60_14,
      stay_60_15,stay_60_16,stay_60_17,stay_60_18,stay_60_19,stay_60_20,stay_60_21,by simp⟩

#print axioms checked60
end Erdos151.Cap21.Limit.StepThree
