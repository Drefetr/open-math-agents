import FrontierOff
import FrontierStay
import FrontierTag
import FrontierRows

namespace Erdos151.Cap21.Limit.Frontier

theorem certified : Certified := by
  refine ⟨sides,?_,?_,?_⟩
  · apply List.all_eq_true.mp
    change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].all offTest) = true
    simp only [List.all_cons, List.all_nil, off_0, off_1, off_2, off_3, off_4, off_5,
      off_6, off_7, off_8, off_9, off_10, off_11,
      off_12, off_13, off_14, off_15, off_16, off_17,
      off_18, off_19, off_20, off_21, Bool.and_true]
  · apply List.all_eq_true.mp
    change ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].all tagTest) = true
    simp only [List.all_cons, List.all_nil, tag_8, tag_9, tag_10, tag_11, tag_12, tag_13,
      tag_14, tag_15, tag_16, tag_17, tag_18, tag_19,
      tag_20, tag_21, Bool.and_true]
  · apply List.all_eq_true.mp
    change ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].all stayTest) = true
    simp only [List.all_cons, List.all_nil, stay_8, stay_9, stay_10, stay_11, stay_12, stay_13,
      stay_14, stay_15, stay_16, stay_17, stay_18, stay_19,
      stay_20, stay_21, Bool.and_true]

#print axioms certified
end Erdos151.Cap21.Limit.Frontier
