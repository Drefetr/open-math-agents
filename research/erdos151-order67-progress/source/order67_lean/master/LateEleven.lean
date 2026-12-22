import order67_lean.master.LateDose

/-! The eleven upper graphs surviving the four projection tests each
require eight edges at an ordinary position of the common core. -/
namespace Erdos151.Order67.Master.Region14.Quad

def upper0 : Matrix := ⟨0,8,[8664, 6628, 25842, 3697, 7309, 27150, 3343, 4887, 17603, 29864, 4956, 28794, 28306, 23077, 15140]⟩
theorem upper0_bad : impossible upper0 :=
  overload upper0 2 25842 [3813, 3863, 5423, 12668, 19087, 21677] (by decide +kernel)

def upper1 : Matrix := ⟨3,9,[7112, 4588, 1778, 10787, 31908, 2846, 29703, 4887, 27811, 16557, 26964, 5433, 26835, 21848, 14160]⟩
theorem upper1_bad : impossible upper1 :=
  overload upper1 4 31908 [3315, 5407, 10483, 13079, 18908, 20767] (by decide +kernel)

def upper2 : Matrix := ⟨8,12,[8080, 4588, 17266, 11346, 2733, 27798, 3726, 5235, 12807, 17749, 25321, 8313, 16771, 19752, 13860]⟩
theorem upper2_bad : impossible upper2 :=
  overload upper2 5 27798 [2735, 5183, 12413, 13427, 14947, 17723, 18859] (by decide +kernel)

def upper3 : Matrix := ⟨8,12,[8080, 4588, 17266, 27730, 2733, 27798, 3726, 5235, 12807, 17749, 25321, 8313, 16771, 19752, 13868]⟩
theorem upper3_bad : impossible upper3 :=
  overload upper3 5 27798 [2735, 5183, 12413, 13427, 14947, 17779, 18859] (by decide +kernel)

def upper4 : Matrix := ⟨8,12,[8080, 4588, 17266, 11346, 2733, 27798, 3726, 5235, 12807, 17749, 25321, 24697, 16771, 19752, 15908]⟩
theorem upper4_bad : impossible upper4 :=
  overload upper4 5 27798 [1978, 2735, 5183, 12413, 13427, 14947, 17723] (by decide +kernel)

def upper5 : Matrix := ⟨8,12,[8080, 4588, 17266, 15442, 2733, 27798, 3726, 5235, 12807, 17749, 25321, 8313, 16779, 19752, 13860]⟩
theorem upper5_bad : impossible upper5 :=
  overload upper5 5 27798 [2735, 12413, 13427, 14947, 16765, 17723, 18859] (by decide +kernel)

def upper6 : Matrix := ⟨8,12,[8080, 4588, 17266, 27730, 2733, 27798, 3726, 5235, 12807, 17749, 25321, 8313, 16771, 19752, 13868]⟩
theorem upper6_bad : impossible upper6 :=
  overload upper6 5 27798 [2735, 5183, 12413, 13427, 14947, 17779, 18859] (by decide +kernel)

def upper7 : Matrix := ⟨8,12,[8080, 4588, 17266, 15442, 2733, 27798, 3726, 5235, 12807, 17749, 25321, 24697, 16779, 19752, 15908]⟩
theorem upper7_bad : impossible upper7 :=
  overload upper7 5 27798 [1978, 2735, 12413, 13427, 14947, 16765, 17723] (by decide +kernel)

def upper8 : Matrix := ⟨8,12,[8080, 4588, 12914, 19794, 2733, 27798, 3726, 1395, 14475, 13397, 25321, 16761, 17159, 18212, 15400]⟩
theorem upper8_bad : impossible upper8 :=
  overload upper8 5 27798 [2735, 10923, 13371, 16765, 17779, 19314] (by decide +kernel)

def upper9 : Matrix := ⟨8,12,[8080, 4588, 12914, 27730, 2733, 27798, 3726, 1395, 14467, 13397, 25321, 16761, 17159, 18220, 15400]⟩
theorem upper9_bad : impossible upper9 :=
  overload upper9 5 27798 [1343, 2735, 10923, 13427, 16765, 17779, 19314] (by decide +kernel)

def upper10 : Matrix := ⟨8,12,[8080, 4588, 12914, 19794, 2733, 27798, 3726, 1395, 12427, 13397, 25321, 24697, 17159, 20260, 15400]⟩
theorem upper10_bad : impossible upper10 :=
  overload upper10 5 27798 [2735, 5818, 13371, 16765, 17779, 19299] (by decide +kernel)

private def entries : List {r : Matrix // impossible r} := [
    ⟨upper0,upper0_bad⟩,
    ⟨upper1,upper1_bad⟩,
    ⟨upper2,upper2_bad⟩,
    ⟨upper3,upper3_bad⟩,
    ⟨upper4,upper4_bad⟩,
    ⟨upper5,upper5_bad⟩,
    ⟨upper6,upper6_bad⟩,
    ⟨upper7,upper7_bad⟩,
    ⟨upper8,upper8_bad⟩,
    ⟨upper9,upper9_bad⟩,
    ⟨upper10,upper10_bad⟩]

def survivors := entries.map Subtype.val

theorem overloaded {r : Matrix} (m : r ∈ survivors) : impossible r := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
  exact w.property

end Erdos151.Order67.Master.Region14.Quad
