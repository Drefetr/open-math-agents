import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle32 : plan32.idleLine := by decide +kernel
theorem lines32 : caps32.side := by decide +kernel
theorem vectors32 : plan32.vectors := by decide +kernel
theorem table32 : fast32.checked := by decide +kernel

theorem tag_32_8 : caps32.tagTest 8 := by decide +kernel
theorem tag_32_9 : caps32.tagTest 9 := by decide +kernel
theorem tag_32_10 : caps32.tagTest 10 := by decide +kernel
theorem tag_32_11 : caps32.tagTest 11 := by decide +kernel
theorem tag_32_12 : caps32.tagTest 12 := by decide +kernel
theorem tag_32_13 : caps32.tagTest 13 := by decide +kernel
theorem tag_32_14 : caps32.tagTest 14 := by decide +kernel
theorem tag_32_15 : caps32.tagTest 15 := by decide +kernel
theorem tag_32_16 : caps32.tagTest 16 := by decide +kernel
theorem tag_32_17 : caps32.tagTest 17 := by decide +kernel
theorem tag_32_18 : caps32.tagTest 18 := by decide +kernel
theorem tag_32_19 : caps32.tagTest 19 := by decide +kernel
theorem tag_32_20 : caps32.tagTest 20 := by decide +kernel
theorem tag_32_21 : caps32.tagTest 21 := by decide +kernel
theorem stay_32_8 : fast32.test 8 := by decide +kernel
theorem stay_32_9 : fast32.test 9 := by decide +kernel
theorem stay_32_10 : fast32.test 10 := by decide +kernel
theorem stay_32_11 : fast32.test 11 := by decide +kernel
theorem stay_32_12 : fast32.test 12 := by decide +kernel
theorem stay_32_13 : fast32.test 13 := by decide +kernel
theorem stay_32_14 : fast32.test 14 := by decide +kernel
theorem stay_32_15 : fast32.test 15 := by decide +kernel
theorem stay_32_16 : fast32.test 16 := by decide +kernel
theorem stay_32_17 : fast32.test 17 := by decide +kernel
theorem stay_32_18 : fast32.test 18 := by decide +kernel
theorem stay_32_19 : fast32.test 19 := by decide +kernel
theorem stay_32_20 : fast32.test 20 := by decide +kernel
theorem stay_32_21 : fast32.test 21 := by decide +kernel

theorem checked32 : Certified caps32 := by
  refine ⟨lines32,idle32,vectors32,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps32.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_32_8,tag_32_9,tag_32_10,tag_32_11,tag_32_12,tag_32_13,tag_32_14,
      tag_32_15,tag_32_16,tag_32_17,tag_32_18,tag_32_19,tag_32_20,tag_32_21,by simp⟩
  · apply checkStay table32
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast32.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_32_8,stay_32_9,stay_32_10,stay_32_11,stay_32_12,stay_32_13,stay_32_14,
      stay_32_15,stay_32_16,stay_32_17,stay_32_18,stay_32_19,stay_32_20,stay_32_21,by simp⟩

#print axioms checked32
end Erdos151.Cap21.Limit.StepThree
