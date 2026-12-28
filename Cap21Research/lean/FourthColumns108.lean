import FourthPlans

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle108 : plan108.idleLine := by decide +kernel
theorem lines108 : caps108.side := by decide +kernel
theorem vectors108 : plan108.vectors := by decide +kernel
theorem table108 : fast108.checked := by decide +kernel

theorem tag_108_8 : caps108.tagTest 8 := by decide +kernel
theorem tag_108_9 : caps108.tagTest 9 := by decide +kernel
theorem tag_108_10 : caps108.tagTest 10 := by decide +kernel
theorem tag_108_11 : caps108.tagTest 11 := by decide +kernel
theorem tag_108_12 : caps108.tagTest 12 := by decide +kernel
theorem tag_108_13 : caps108.tagTest 13 := by decide +kernel
theorem tag_108_14 : caps108.tagTest 14 := by decide +kernel
theorem tag_108_15 : caps108.tagTest 15 := by decide +kernel
theorem tag_108_16 : caps108.tagTest 16 := by decide +kernel
theorem tag_108_17 : caps108.tagTest 17 := by decide +kernel
theorem tag_108_18 : caps108.tagTest 18 := by decide +kernel
theorem tag_108_19 : caps108.tagTest 19 := by decide +kernel
theorem tag_108_20 : caps108.tagTest 20 := by decide +kernel
theorem tag_108_21 : caps108.tagTest 21 := by decide +kernel
theorem stay_108_8 : fast108.test 8 := by decide +kernel
theorem stay_108_9 : fast108.test 9 := by decide +kernel
theorem stay_108_10 : fast108.test 10 := by decide +kernel
theorem stay_108_11 : fast108.test 11 := by decide +kernel
theorem stay_108_12 : fast108.test 12 := by decide +kernel
theorem stay_108_13 : fast108.test 13 := by decide +kernel
theorem stay_108_14 : fast108.test 14 := by decide +kernel
theorem stay_108_15 : fast108.test 15 := by decide +kernel
theorem stay_108_16 : fast108.test 16 := by decide +kernel
theorem stay_108_17 : fast108.test 17 := by decide +kernel
theorem stay_108_18 : fast108.test 18 := by decide +kernel
theorem stay_108_19 : fast108.test 19 := by decide +kernel
theorem stay_108_20 : fast108.test 20 := by decide +kernel
theorem stay_108_21 : fast108.test 21 := by decide +kernel

theorem checked108 : Certified caps108 := by
  refine ⟨lines108,idle108,vectors108,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps108.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_108_8,tag_108_9,tag_108_10,tag_108_11,tag_108_12,tag_108_13,tag_108_14,
      tag_108_15,tag_108_16,tag_108_17,tag_108_18,tag_108_19,tag_108_20,tag_108_21,by simp⟩
  · apply checkStay table108
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast108.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_108_8,stay_108_9,stay_108_10,stay_108_11,stay_108_12,stay_108_13,stay_108_14,
      stay_108_15,stay_108_16,stay_108_17,stay_108_18,stay_108_19,stay_108_20,stay_108_21,by simp⟩

#print axioms checked108
end Erdos151.Cap21.Limit.StepFour
