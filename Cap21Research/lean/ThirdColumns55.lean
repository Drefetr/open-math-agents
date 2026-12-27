import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle55 : plan55.idleLine := by decide +kernel
theorem lines55 : caps55.side := by decide +kernel
theorem vectors55 : plan55.vectors := by decide +kernel
theorem table55 : fast55.checked := by decide +kernel

theorem tag_55_8 : caps55.tagTest 8 := by decide +kernel
theorem tag_55_9 : caps55.tagTest 9 := by decide +kernel
theorem tag_55_10 : caps55.tagTest 10 := by decide +kernel
theorem tag_55_11 : caps55.tagTest 11 := by decide +kernel
theorem tag_55_12 : caps55.tagTest 12 := by decide +kernel
theorem tag_55_13 : caps55.tagTest 13 := by decide +kernel
theorem tag_55_14 : caps55.tagTest 14 := by decide +kernel
theorem tag_55_15 : caps55.tagTest 15 := by decide +kernel
theorem tag_55_16 : caps55.tagTest 16 := by decide +kernel
theorem tag_55_17 : caps55.tagTest 17 := by decide +kernel
theorem tag_55_18 : caps55.tagTest 18 := by decide +kernel
theorem tag_55_19 : caps55.tagTest 19 := by decide +kernel
theorem tag_55_20 : caps55.tagTest 20 := by decide +kernel
theorem tag_55_21 : caps55.tagTest 21 := by decide +kernel
theorem stay_55_8 : fast55.test 8 := by decide +kernel
theorem stay_55_9 : fast55.test 9 := by decide +kernel
theorem stay_55_10 : fast55.test 10 := by decide +kernel
theorem stay_55_11 : fast55.test 11 := by decide +kernel
theorem stay_55_12 : fast55.test 12 := by decide +kernel
theorem stay_55_13 : fast55.test 13 := by decide +kernel
theorem stay_55_14 : fast55.test 14 := by decide +kernel
theorem stay_55_15 : fast55.test 15 := by decide +kernel
theorem stay_55_16 : fast55.test 16 := by decide +kernel
theorem stay_55_17 : fast55.test 17 := by decide +kernel
theorem stay_55_18 : fast55.test 18 := by decide +kernel
theorem stay_55_19 : fast55.test 19 := by decide +kernel
theorem stay_55_20 : fast55.test 20 := by decide +kernel
theorem stay_55_21 : fast55.test 21 := by decide +kernel

theorem checked55 : Certified caps55 := by
  refine ⟨lines55,idle55,vectors55,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps55.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_55_8,tag_55_9,tag_55_10,tag_55_11,tag_55_12,tag_55_13,tag_55_14,
      tag_55_15,tag_55_16,tag_55_17,tag_55_18,tag_55_19,tag_55_20,tag_55_21,by simp⟩
  · apply checkStay table55
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast55.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_55_8,stay_55_9,stay_55_10,stay_55_11,stay_55_12,stay_55_13,stay_55_14,
      stay_55_15,stay_55_16,stay_55_17,stay_55_18,stay_55_19,stay_55_20,stay_55_21,by simp⟩

#print axioms checked55
end Erdos151.Cap21.Limit.StepThree
