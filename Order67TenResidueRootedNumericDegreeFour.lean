import Order67TenResidueRootedNumericDegreeFourBase
import Order67TenResidueRootedNumeric56A
import Order67TenResidueRootedNumeric56B
import Order67TenResidueRootedNumeric56C
import Order67TenResidueRootedNumeric56D
import Order67TenResidueRootedNumeric56E
import Order67TenResidueRootedNumeric56F

/-! Assemble exact-width checks for degree-four rooted residue completions. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check40 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 40 j packedCommon40 packedTouching40 = true := by
  decide +kernel

theorem check46 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 46 j packedCommon46 packedTouching46 = true := by
  decide +kernel

theorem check55 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 55 j packedCommon55 packedTouching55 = true := by
  decide +kernel

theorem check56 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 56 j packedCommon56 packedTouching56 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · apply checkOutside_of_profiles _ _ _ _ [[3, 3, 2, 2]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width56_1_0
  · apply checkOutside_of_profiles _ _ _ _ [[3, 2, 2, 2], [3, 2, 3, 1], [3, 3, 2, 1], [4, 2, 2, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width56_2_0, width56_2_1, width56_2_2, width56_2_3⟩
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 3], [2, 2, 3, 2], [2, 3, 2, 2], [3, 2, 2, 2]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width56_3_0, width56_3_1, width56_3_2, width56_3_3⟩
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 2], [2, 3, 1, 2], [3, 2, 2, 1], [3, 3, 1, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width56_4_0, width56_4_1, width56_4_2, width56_4_3⟩
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 2], [2, 2, 3, 1], [2, 2, 4, 0], [2, 3, 2, 1], [2, 3, 3, 0], [2, 4, 2, 0], [3, 2, 2, 1], [3, 2, 3, 0], [3, 3, 2, 0], [4, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width56_6_0, width56_6_1, width56_6_2, width56_6_3, width56_6_4, width56_6_5, width56_6_6, width56_6_7, width56_6_8, width56_6_9⟩

private def catalogue57_6_0 : List (List Nat) :=
  []

private theorem coverage57_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon57 packedTouching57 (inCatalogue 4 catalogue57_6_0) [2, 2, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `57_6_0`. -/
abbrev exactTwelveAtlasRows57_6_0 := catalogue57_6_0

theorem exactTwelveAtlasCoverage57_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon57 packedTouching57 (inCatalogue 4 exactTwelveAtlasRows57_6_0) [2, 2, 2, 0] = true :=
  coverage57_6_0

private theorem width57_6_0 :
    checkAt 57 6 packedCommon57 packedTouching57 [2, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue57_6_0 coverage57_6_0
  rfl

theorem check57 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 57 j packedCommon57 packedTouching57 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width57_6_0

private def catalogue63_2_0 : List (List Nat) :=
  []

private theorem coverage63_2_0 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_2_0) [3, 2, 2, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `63_2_0`. -/
abbrev exactTwelveAtlasRows63_2_0 := catalogue63_2_0

theorem exactTwelveAtlasCoverage63_2_0 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 exactTwelveAtlasRows63_2_0) [3, 2, 2, 1] = true :=
  coverage63_2_0

private theorem width63_2_0 :
    checkAt 63 2 packedCommon63 packedTouching63 [3, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_2_0 coverage63_2_0
  rfl

private def catalogue63_3_0 : List (List Nat) :=
  []

private theorem coverage63_3_0 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_3_0) [2, 2, 2, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `63_3_0`. -/
abbrev exactTwelveAtlasRows63_3_0 := catalogue63_3_0

theorem exactTwelveAtlasCoverage63_3_0 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 exactTwelveAtlasRows63_3_0) [2, 2, 2, 2] = true :=
  coverage63_3_0

private theorem width63_3_0 :
    checkAt 63 3 packedCommon63 packedTouching63 [2, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_3_0 coverage63_3_0
  rfl

private def catalogue63_6_0 : List (List Nat) :=
  []

private theorem coverage63_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_6_0) [2, 2, 2, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `63_6_0`. -/
abbrev exactTwelveAtlasRows63_6_0 := catalogue63_6_0

theorem exactTwelveAtlasCoverage63_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 exactTwelveAtlasRows63_6_0) [2, 2, 2, 1] = true :=
  coverage63_6_0

private theorem width63_6_0 :
    checkAt 63 6 packedCommon63 packedTouching63 [2, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_6_0 coverage63_6_0
  rfl

private def catalogue63_6_1 : List (List Nat) :=
  []

private theorem coverage63_6_1 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_6_1) [2, 2, 3, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `63_6_1`. -/
abbrev exactTwelveAtlasRows63_6_1 := catalogue63_6_1

theorem exactTwelveAtlasCoverage63_6_1 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 exactTwelveAtlasRows63_6_1) [2, 2, 3, 0] = true :=
  coverage63_6_1

private theorem width63_6_1 :
    checkAt 63 6 packedCommon63 packedTouching63 [2, 2, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_6_1 coverage63_6_1
  rfl

private def catalogue63_6_2 : List (List Nat) :=
  []

private theorem coverage63_6_2 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_6_2) [2, 3, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `63_6_2`. -/
abbrev exactTwelveAtlasRows63_6_2 := catalogue63_6_2

theorem exactTwelveAtlasCoverage63_6_2 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 exactTwelveAtlasRows63_6_2) [2, 3, 2, 0] = true :=
  coverage63_6_2

private theorem width63_6_2 :
    checkAt 63 6 packedCommon63 packedTouching63 [2, 3, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_6_2 coverage63_6_2
  rfl

private def catalogue63_6_3 : List (List Nat) :=
  []

private theorem coverage63_6_3 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 catalogue63_6_3) [3, 2, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `63_6_3`. -/
abbrev exactTwelveAtlasRows63_6_3 := catalogue63_6_3

theorem exactTwelveAtlasCoverage63_6_3 :
    checkWidth 7 4 (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon63 packedTouching63 (inCatalogue 4 exactTwelveAtlasRows63_6_3) [3, 2, 2, 0] = true :=
  coverage63_6_3

private theorem width63_6_3 :
    checkAt 63 6 packedCommon63 packedTouching63 [3, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue63_6_3 coverage63_6_3
  rfl

theorem check63 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 63 j packedCommon63 packedTouching63 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[3, 2, 2, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width63_2_0
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 2]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width63_3_0
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 1], [2, 2, 3, 0], [2, 3, 2, 0], [3, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width63_6_0, width63_6_1, width63_6_2, width63_6_3⟩

private def catalogue70_6_0 : List (List Nat) :=
  []

private theorem coverage70_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon70 packedTouching70 (inCatalogue 4 catalogue70_6_0) [2, 2, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `70_6_0`. -/
abbrev exactTwelveAtlasRows70_6_0 := catalogue70_6_0

theorem exactTwelveAtlasCoverage70_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon70 packedTouching70 (inCatalogue 4 exactTwelveAtlasRows70_6_0) [2, 2, 2, 0] = true :=
  coverage70_6_0

private theorem width70_6_0 :
    checkAt 70 6 packedCommon70 packedTouching70 [2, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue70_6_0 coverage70_6_0
  rfl

theorem check70 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 70 j packedCommon70 packedTouching70 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width70_6_0

private def catalogue76_2_0 : List (List Nat) :=
  []

private theorem coverage76_2_0 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_2_0) [3, 2, 2, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `76_2_0`. -/
abbrev exactTwelveAtlasRows76_2_0 := catalogue76_2_0

theorem exactTwelveAtlasCoverage76_2_0 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 exactTwelveAtlasRows76_2_0) [3, 2, 2, 1] = true :=
  coverage76_2_0

private theorem width76_2_0 :
    checkAt 76 2 packedCommon76 packedTouching76 [3, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_2_0 coverage76_2_0
  rfl

private def block76_3_0_0 : List (List Nat) :=
  [[12, 72, 48, 48],
   [18, 48, 72, 72],
   [48, 18, 72, 72],
   [48, 48, 12, 72],
   [48, 48, 72, 12],
   [48, 48, 72, 72],
   [72, 12, 48, 48],
   [72, 72, 18, 48]]

private theorem leaves76_3_0_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block76_3_0_0 = true := by
  decide +kernel

private def block76_3_0_1 : List (List Nat) :=
  [[72, 72, 48, 18],
   [72, 72, 48, 48]]

private theorem leaves76_3_0_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block76_3_0_1 = true := by
  decide +kernel

private def catalogue76_3_0 : List (List Nat) :=
  block76_3_0_0 ++ block76_3_0_1

private theorem coverage76_3_0 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_3_0) [2, 2, 2, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `76_3_0`. -/
abbrev exactTwelveAtlasRows76_3_0 := catalogue76_3_0

theorem exactTwelveAtlasCoverage76_3_0 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 exactTwelveAtlasRows76_3_0) [2, 2, 2, 2] = true :=
  coverage76_3_0

private theorem width76_3_0 :
    checkAt 76 3 packedCommon76 packedTouching76 [2, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_3_0 coverage76_3_0
  simp only [catalogue76_3_0, checkedLeaves_append, Bool.and_true, leaves76_3_0_0, leaves76_3_0_1]

private def catalogue76_6_0 : List (List Nat) :=
  []

private theorem coverage76_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_6_0) [2, 2, 2, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `76_6_0`. -/
abbrev exactTwelveAtlasRows76_6_0 := catalogue76_6_0

theorem exactTwelveAtlasCoverage76_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 exactTwelveAtlasRows76_6_0) [2, 2, 2, 1] = true :=
  coverage76_6_0

private theorem width76_6_0 :
    checkAt 76 6 packedCommon76 packedTouching76 [2, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_6_0 coverage76_6_0
  rfl

private def catalogue76_6_1 : List (List Nat) :=
  []

private theorem coverage76_6_1 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_6_1) [2, 2, 3, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `76_6_1`. -/
abbrev exactTwelveAtlasRows76_6_1 := catalogue76_6_1

theorem exactTwelveAtlasCoverage76_6_1 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 exactTwelveAtlasRows76_6_1) [2, 2, 3, 0] = true :=
  coverage76_6_1

private theorem width76_6_1 :
    checkAt 76 6 packedCommon76 packedTouching76 [2, 2, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_6_1 coverage76_6_1
  rfl

private def catalogue76_6_2 : List (List Nat) :=
  []

private theorem coverage76_6_2 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_6_2) [2, 3, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `76_6_2`. -/
abbrev exactTwelveAtlasRows76_6_2 := catalogue76_6_2

theorem exactTwelveAtlasCoverage76_6_2 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 exactTwelveAtlasRows76_6_2) [2, 3, 2, 0] = true :=
  coverage76_6_2

private theorem width76_6_2 :
    checkAt 76 6 packedCommon76 packedTouching76 [2, 3, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_6_2 coverage76_6_2
  rfl

private def catalogue76_6_3 : List (List Nat) :=
  []

private theorem coverage76_6_3 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 catalogue76_6_3) [3, 2, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `76_6_3`. -/
abbrev exactTwelveAtlasRows76_6_3 := catalogue76_6_3

theorem exactTwelveAtlasCoverage76_6_3 :
    checkWidth 7 4 (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon76 packedTouching76 (inCatalogue 4 exactTwelveAtlasRows76_6_3) [3, 2, 2, 0] = true :=
  coverage76_6_3

private theorem width76_6_3 :
    checkAt 76 6 packedCommon76 packedTouching76 [3, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue76_6_3 coverage76_6_3
  rfl

theorem check76 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 76 j packedCommon76 packedTouching76 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[3, 2, 2, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width76_2_0
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 2]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width76_3_0
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 1], [2, 2, 3, 0], [2, 3, 2, 0], [3, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width76_6_0, width76_6_1, width76_6_2, width76_6_3⟩

private def catalogue88_6_0 : List (List Nat) :=
  []

private theorem coverage88_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon88 packedTouching88 (inCatalogue 4 catalogue88_6_0) [2, 2, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `88_6_0`. -/
abbrev exactTwelveAtlasRows88_6_0 := catalogue88_6_0

theorem exactTwelveAtlasCoverage88_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon88 packedTouching88 (inCatalogue 4 exactTwelveAtlasRows88_6_0) [2, 2, 2, 0] = true :=
  coverage88_6_0

private theorem width88_6_0 :
    checkAt 88 6 packedCommon88 packedTouching88 [2, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue88_6_0 coverage88_6_0
  rfl

theorem check88 :
    ∀ j : Fin 7, j.val ∈ goodFour → checkOutside 88 j packedCommon88 packedTouching88 = true := by
  intro j hj
  fin_cases j
  · simp [goodFour] at hj
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[2, 2, 2, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width88_6_0

end Erdos151.Order67.TenResidueRooted
