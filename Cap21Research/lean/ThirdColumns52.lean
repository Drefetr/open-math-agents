import ThirdPlans

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem idle52 : plan52.idleLine := by decide +kernel
theorem lines52 : caps52.side := by decide +kernel
theorem vectors52 : plan52.vectors := by decide +kernel
theorem table52 : fast52.checked := by decide +kernel

theorem tag_52_8 : caps52.tagTest 8 := by decide +kernel
theorem tag_52_9 : caps52.tagTest 9 := by decide +kernel
theorem tag_52_10 : caps52.tagTest 10 := by decide +kernel
theorem tag_52_11 : caps52.tagTest 11 := by decide +kernel
theorem tag_52_12 : caps52.tagTest 12 := by decide +kernel
theorem tag_52_13 : caps52.tagTest 13 := by decide +kernel
theorem tag_52_14 : caps52.tagTest 14 := by decide +kernel
theorem tag_52_15 : caps52.tagTest 15 := by decide +kernel
theorem tag_52_16 : caps52.tagTest 16 := by decide +kernel
theorem tag_52_17 : caps52.tagTest 17 := by decide +kernel
theorem tag_52_18 : caps52.tagTest 18 := by decide +kernel
theorem tag_52_19 : caps52.tagTest 19 := by decide +kernel
theorem tag_52_20 : caps52.tagTest 20 := by decide +kernel
theorem tag_52_21 : caps52.tagTest 21 := by decide +kernel
theorem stay_52_8 : fast52.test 8 := by decide +kernel
theorem stay_52_9 : fast52.test 9 := by decide +kernel
theorem stay_52_10 : fast52.test 10 := by decide +kernel
theorem stay_52_11 : fast52.test 11 := by decide +kernel
theorem stay_52_12 : fast52.test 12 := by decide +kernel
theorem stay_52_13 : fast52.test 13 := by decide +kernel
theorem stay_52_14 : fast52.test 14 := by decide +kernel
theorem stay_52_15 : fast52.test 15 := by decide +kernel
theorem stay_52_16 : fast52.test 16 := by decide +kernel
theorem stay_52_17 : fast52.test 17 := by decide +kernel
theorem stay_52_18 : fast52.test 18 := by decide +kernel
theorem stay_52_19 : fast52.test 19 := by decide +kernel
theorem stay_52_20 : fast52.test 20 := by decide +kernel
theorem stay_52_21 : fast52.test 21 := by decide +kernel

theorem checked52 : Certified caps52 := by
  refine ⟨lines52,idle52,vectors52,?_,?_⟩
  · change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], caps52.tagTest v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨tag_52_8,tag_52_9,tag_52_10,tag_52_11,tag_52_12,tag_52_13,tag_52_14,
      tag_52_15,tag_52_16,tag_52_17,tag_52_18,tag_52_19,tag_52_20,tag_52_21,by simp⟩
  · apply checkStay table52
    change ∀ v ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], fast52.test v = true
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨stay_52_8,stay_52_9,stay_52_10,stay_52_11,stay_52_12,stay_52_13,stay_52_14,
      stay_52_15,stay_52_16,stay_52_17,stay_52_18,stay_52_19,stay_52_20,stay_52_21,by simp⟩

#print axioms checked52
end Erdos151.Cap21.Limit.StepThree
