import Order67TenResidueRootedCaseCheck
import Order67TriangleFreeAtlasEightLevel3
import Order67TriangleFreeAtlasEightLevel8
import Mathlib.Tactic.FinCases

/-! Closed numeric replay of degree-3 rooted residue completions. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def allAtlasThree : List Nat := [0, 1, 2]

private abbrev packedCommon211 : Nat := 6277101735386703152033556252591221224735761190757565006647
private abbrev packedTouching211 : Nat := 113379904754063446484605396734027438853412806599109687270709542313524694351872
private abbrev packedCommon215 : Nat := 6277101735386703152033556252591221224735761190757565006655
private abbrev packedTouching215 : Nat := 106142899176731184270239891312522777064822428070624114213270585184786636079104
private abbrev packedCommon243 : Nat := 1461524025528669747587240850275508379479124939039
private abbrev packedTouching243 : Nat := 108047409337361090734318084105256749856096934184878864583656989250711980081152

private def checkOutside (i : Nat) (j : Fin 3) (common touching : Nat) : Bool :=
  checkPair 8 3 (atlasLevel8Rows[i]?.getD #[]) (atlasLevel3Rows[j.val]?.getD #[]) common touching

private def checkAt (i : Nat) (j : Fin 3) (common touching : Nat) (widths : List Nat) : Bool :=
  let outside := atlasLevel8Rows[i]?.getD #[]
  let neighbors := atlasLevel3Rows[j.val]?.getD #[]
  checkWidth 8 3 outside neighbors common touching (leaf 8 3 outside neighbors) widths

private theorem checkOutside_of_profiles (i : Nat) (j : Fin 3) (common touching : Nat)
    (profiles : List (List Nat))
    (hProfiles : exactWidths 8 3 (atlasLevel3Rows[j.val]?.getD #[])
      (residualRootEdgeBudget 8 3 (atlasLevel8Rows[i]?.getD #[]) (atlasLevel3Rows[j.val]?.getD #[]) 26) = profiles)
    (hCheck : profiles.all (checkAt i j common touching) = true) : checkOutside i j common touching = true := by
  unfold checkOutside checkPair
  dsimp only
  rw [hProfiles]
  exact hCheck

theorem check211 :
    ∀ j : Fin 3, j.val ∈ allAtlasThree → checkOutside 211 j packedCommon211 packedTouching211 = true := by
  decide +kernel

private def block215_1_0_0 : List (List Nat) :=
  [[27, 64, 64],
   [39, 128, 128],
   [86, 8, 8],
   [105, 16, 16],
   [149, 32, 32],
   [170, 4, 4],
   [204, 2, 2],
   [240, 1, 1]]

private theorem leaves215_1_0_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[1]?.getD #[]) block215_1_0_0 = true := by
  decide +kernel

private def catalogue215_1_0 : List (List Nat) :=
  block215_1_0_0

private theorem coverage215_1_0 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[1]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_1_0) [4, 1, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `215_1_0`. -/
abbrev exactTwelveAtlasRows215_1_0 := catalogue215_1_0

theorem exactTwelveAtlasCoverage215_1_0 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[1]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 exactTwelveAtlasRows215_1_0) [4, 1, 1] = true :=
  coverage215_1_0

private theorem width215_1_0 :
    checkAt 215 1 packedCommon215 packedTouching215 [4, 1, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_1_0 coverage215_1_0
  simp only [catalogue215_1_0, leaves215_1_0_0]

private def block215_2_0_0 : List (List Nat) :=
  [[1, 240, 0],
   [2, 204, 0],
   [4, 170, 0],
   [8, 86, 0],
   [16, 105, 0],
   [32, 149, 0],
   [64, 27, 0],
   [128, 39, 0]]

private theorem leaves215_2_0_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_0_0 = true := by
  decide +kernel

private def catalogue215_2_0 : List (List Nat) :=
  block215_2_0_0

private theorem coverage215_2_0 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_2_0) [1, 4, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `215_2_0`. -/
abbrev exactTwelveAtlasRows215_2_0 := catalogue215_2_0

theorem exactTwelveAtlasCoverage215_2_0 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 exactTwelveAtlasRows215_2_0) [1, 4, 0] = true :=
  coverage215_2_0

private theorem width215_2_0 :
    checkAt 215 2 packedCommon215 packedTouching215 [1, 4, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_2_0 coverage215_2_0
  simp only [catalogue215_2_0, leaves215_2_0_0]

private def block215_2_1_0 : List (List Nat) :=
  [[5, 162, 0],
   [5, 176, 0],
   [6, 168, 0],
   [6, 200, 0],
   [9, 82, 0],
   [9, 112, 0],
   [10, 84, 0],
   [10, 196, 0]]

private theorem leaves215_2_1_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_0 = true := by
  decide +kernel

private def block215_2_1_1 : List (List Nat) :=
  [[12, 82, 0],
   [12, 162, 0],
   [12, 194, 0],
   [17, 104, 0],
   [17, 224, 0],
   [18, 73, 0],
   [18, 76, 0],
   [24, 67, 0]]

private theorem leaves215_2_1_1 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_1 = true := by
  decide +kernel

private def block215_2_1_2 : List (List Nat) :=
  [[24, 70, 0],
   [24, 97, 0],
   [33, 148, 0],
   [33, 208, 0],
   [34, 133, 0],
   [34, 140, 0],
   [36, 131, 0],
   [36, 138, 0]]

private theorem leaves215_2_1_2 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_2 = true := by
  decide +kernel

private def block215_2_1_3 : List (List Nat) :=
  [[36, 145, 0],
   [48, 73, 0],
   [48, 133, 0],
   [48, 193, 0],
   [65, 26, 0],
   [65, 56, 0],
   [65, 176, 0],
   [66, 25, 0]]

private theorem leaves215_2_1_3 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_3 = true := by
  decide +kernel

private def block215_2_1_4 : List (List Nat) :=
  [[66, 28, 0],
   [66, 140, 0],
   [68, 26, 0],
   [68, 138, 0],
   [72, 19, 0],
   [72, 22, 0],
   [80, 11, 0],
   [80, 41, 0]]

private theorem leaves215_2_1_4 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_4 = true := by
  decide +kernel

private def block215_2_1_5 : List (List Nat) :=
  [[96, 25, 0],
   [96, 145, 0],
   [129, 38, 0],
   [129, 52, 0],
   [129, 112, 0],
   [130, 37, 0],
   [130, 44, 0],
   [130, 76, 0]]

private theorem leaves215_2_1_5 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_5 = true := by
  decide +kernel

private def block215_2_1_6 : List (List Nat) :=
  [[132, 35, 0],
   [132, 42, 0],
   [136, 38, 0],
   [136, 70, 0],
   [144, 37, 0],
   [144, 97, 0],
   [160, 7, 0],
   [160, 21, 0]]

private theorem leaves215_2_1_6 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_1_6 = true := by
  decide +kernel

private def catalogue215_2_1 : List (List Nat) :=
  block215_2_1_0 ++ block215_2_1_1 ++ block215_2_1_2 ++ block215_2_1_3 ++ block215_2_1_4 ++ block215_2_1_5 ++ block215_2_1_6

private theorem coverage215_2_1 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_2_1) [2, 3, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `215_2_1`. -/
abbrev exactTwelveAtlasRows215_2_1 := catalogue215_2_1

theorem exactTwelveAtlasCoverage215_2_1 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 exactTwelveAtlasRows215_2_1) [2, 3, 0] = true :=
  coverage215_2_1

private theorem width215_2_1 :
    checkAt 215 2 packedCommon215 packedTouching215 [2, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_2_1 coverage215_2_1
  simp only [catalogue215_2_1, checkedLeaves_append, Bool.and_true, leaves215_2_1_0, leaves215_2_1_1, leaves215_2_1_2, leaves215_2_1_3, leaves215_2_1_4, leaves215_2_1_5, leaves215_2_1_6]

private def block215_2_2_0 : List (List Nat) :=
  [[7, 160, 0],
   [11, 80, 0],
   [19, 72, 0],
   [21, 160, 0],
   [22, 72, 0],
   [25, 66, 0],
   [25, 96, 0],
   [26, 65, 0]]

private theorem leaves215_2_2_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_0 = true := by
  decide +kernel

private def block215_2_2_1 : List (List Nat) :=
  [[26, 68, 0],
   [28, 66, 0],
   [35, 132, 0],
   [37, 130, 0],
   [37, 144, 0],
   [38, 129, 0],
   [38, 136, 0],
   [41, 80, 0]]

private theorem leaves215_2_2_1 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_1 = true := by
  decide +kernel

private def block215_2_2_2 : List (List Nat) :=
  [[42, 132, 0],
   [44, 130, 0],
   [52, 129, 0],
   [56, 65, 0],
   [67, 24, 0],
   [70, 24, 0],
   [70, 136, 0],
   [73, 18, 0]]

private theorem leaves215_2_2_2 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_2 = true := by
  decide +kernel

private def block215_2_2_3 : List (List Nat) :=
  [[73, 48, 0],
   [76, 18, 0],
   [76, 130, 0],
   [82, 9, 0],
   [82, 12, 0],
   [84, 10, 0],
   [97, 24, 0],
   [97, 144, 0]]

private theorem leaves215_2_2_3 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_3 = true := by
  decide +kernel

private def block215_2_2_4 : List (List Nat) :=
  [[104, 17, 0],
   [112, 9, 0],
   [112, 129, 0],
   [131, 36, 0],
   [133, 34, 0],
   [133, 48, 0],
   [138, 36, 0],
   [138, 68, 0]]

private theorem leaves215_2_2_4 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_4 = true := by
  decide +kernel

private def block215_2_2_5 : List (List Nat) :=
  [[140, 34, 0],
   [140, 66, 0],
   [145, 36, 0],
   [145, 96, 0],
   [148, 33, 0],
   [162, 5, 0],
   [162, 12, 0],
   [168, 6, 0]]

private theorem leaves215_2_2_5 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_5 = true := by
  decide +kernel

private def block215_2_2_6 : List (List Nat) :=
  [[176, 5, 0],
   [176, 65, 0],
   [193, 48, 0],
   [194, 12, 0],
   [196, 10, 0],
   [200, 6, 0],
   [208, 33, 0],
   [224, 17, 0]]

private theorem leaves215_2_2_6 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_2_6 = true := by
  decide +kernel

private def catalogue215_2_2 : List (List Nat) :=
  block215_2_2_0 ++ block215_2_2_1 ++ block215_2_2_2 ++ block215_2_2_3 ++ block215_2_2_4 ++ block215_2_2_5 ++ block215_2_2_6

private theorem coverage215_2_2 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_2_2) [3, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `215_2_2`. -/
abbrev exactTwelveAtlasRows215_2_2 := catalogue215_2_2

theorem exactTwelveAtlasCoverage215_2_2 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 exactTwelveAtlasRows215_2_2) [3, 2, 0] = true :=
  coverage215_2_2

private theorem width215_2_2 :
    checkAt 215 2 packedCommon215 packedTouching215 [3, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_2_2 coverage215_2_2
  simp only [catalogue215_2_2, checkedLeaves_append, Bool.and_true, leaves215_2_2_0, leaves215_2_2_1, leaves215_2_2_2, leaves215_2_2_3, leaves215_2_2_4, leaves215_2_2_5, leaves215_2_2_6]

private def block215_2_3_0 : List (List Nat) :=
  [[27, 64, 0],
   [39, 128, 0],
   [86, 8, 0],
   [105, 16, 0],
   [149, 32, 0],
   [170, 4, 0],
   [204, 2, 0],
   [240, 1, 0]]

private theorem leaves215_2_3_0 :
    checkedLeaves 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[]) block215_2_3_0 = true := by
  decide +kernel

private def catalogue215_2_3 : List (List Nat) :=
  block215_2_3_0

private theorem coverage215_2_3 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 catalogue215_2_3) [4, 1, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `215_2_3`. -/
abbrev exactTwelveAtlasRows215_2_3 := catalogue215_2_3

theorem exactTwelveAtlasCoverage215_2_3 :
    checkWidth 8 3 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel3Rows[2]?.getD #[])
      packedCommon215 packedTouching215 (inCatalogue 3 exactTwelveAtlasRows215_2_3) [4, 1, 0] = true :=
  coverage215_2_3

private theorem width215_2_3 :
    checkAt 215 2 packedCommon215 packedTouching215 [4, 1, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue215_2_3 coverage215_2_3
  simp only [catalogue215_2_3, leaves215_2_3_0]

theorem check215 :
    ∀ j : Fin 3, j.val ∈ allAtlasThree → checkOutside 215 j packedCommon215 packedTouching215 = true := by
  intro j hj
  fin_cases j
  · decide +kernel
  · apply checkOutside_of_profiles _ _ _ _ [[4, 1, 1]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact width215_1_0
  · apply checkOutside_of_profiles _ _ _ _ [[1, 4, 0], [2, 3, 0], [3, 2, 0], [4, 1, 0]]
    · decide +kernel
    · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨width215_2_0, width215_2_1, width215_2_2, width215_2_3⟩

theorem check243 :
    ∀ j : Fin 3, j.val ∈ allAtlasThree → checkOutside 243 j packedCommon243 packedTouching243 = true := by
  decide +kernel

end Erdos151.Order67.TenResidueRooted
