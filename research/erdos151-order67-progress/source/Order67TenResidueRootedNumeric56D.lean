import Order67TenResidueRootedNumericDegreeFourBase

/-! Exact completion checks for one block of degree-four outside representative 56. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def catalogue56_6_0 : List (List Nat) :=
  []

private theorem coverage56_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_0) [2, 2, 2, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_0`. -/
abbrev exactTwelveAtlasRows56_6_0 := catalogue56_6_0

theorem exactTwelveAtlasCoverage56_6_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_0) [2, 2, 2, 2] = true :=
  coverage56_6_0

theorem width56_6_0 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_0 coverage56_6_0
  rfl

private def catalogue56_6_1 : List (List Nat) :=
  []

private theorem coverage56_6_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_1) [2, 2, 3, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_1`. -/
abbrev exactTwelveAtlasRows56_6_1 := catalogue56_6_1

theorem exactTwelveAtlasCoverage56_6_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_1) [2, 2, 3, 1] = true :=
  coverage56_6_1

theorem width56_6_1 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 2, 3, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_1 coverage56_6_1
  rfl

private def catalogue56_6_2 : List (List Nat) :=
  []

private theorem coverage56_6_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_2) [2, 2, 4, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_2`. -/
abbrev exactTwelveAtlasRows56_6_2 := catalogue56_6_2

theorem exactTwelveAtlasCoverage56_6_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_2) [2, 2, 4, 0] = true :=
  coverage56_6_2

theorem width56_6_2 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 2, 4, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_2 coverage56_6_2
  rfl

private def catalogue56_6_3 : List (List Nat) :=
  []

private theorem coverage56_6_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_3) [2, 3, 2, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_3`. -/
abbrev exactTwelveAtlasRows56_6_3 := catalogue56_6_3

theorem exactTwelveAtlasCoverage56_6_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_3) [2, 3, 2, 1] = true :=
  coverage56_6_3

theorem width56_6_3 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 3, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_3 coverage56_6_3
  rfl

private def block56_6_4_0 : List (List Nat) :=
  [[6, 26, 100, 0],
   [6, 100, 26, 0],
   [9, 22, 112, 0],
   [9, 112, 22, 0],
   [10, 22, 100, 0],
   [10, 100, 22, 0],
   [12, 21, 26, 0],
   [12, 22, 26, 0]]

private theorem leaves56_6_4_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_0 = true := by
  decide +kernel

private def block56_6_4_1 : List (List Nat) :=
  [[12, 26, 21, 0],
   [12, 26, 22, 0],
   [12, 49, 82, 0],
   [12, 50, 81, 0],
   [12, 81, 50, 0],
   [12, 82, 49, 0],
   [17, 14, 104, 0],
   [17, 104, 14, 0]]

private theorem leaves56_6_4_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_1 = true := by
  decide +kernel

private def block56_6_4_2 : List (List Nat) :=
  [[18, 14, 100, 0],
   [18, 100, 14, 0],
   [20, 13, 26, 0],
   [20, 14, 26, 0],
   [20, 26, 13, 0],
   [20, 26, 14, 0],
   [20, 41, 74, 0],
   [20, 42, 73, 0]]

private theorem leaves56_6_4_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_2 = true := by
  decide +kernel

private def block56_6_4_3 : List (List Nat) :=
  [[20, 73, 42, 0],
   [20, 74, 41, 0],
   [24, 13, 21, 0],
   [24, 13, 22, 0],
   [24, 14, 21, 0],
   [24, 14, 22, 0],
   [24, 21, 13, 0],
   [24, 21, 14, 0]]

private theorem leaves56_6_4_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_3 = true := by
  decide +kernel

private def block56_6_4_4 : List (List Nat) :=
  [[24, 22, 13, 0],
   [24, 22, 14, 0],
   [24, 37, 70, 0],
   [24, 38, 69, 0],
   [24, 38, 70, 0],
   [24, 69, 38, 0],
   [24, 70, 37, 0],
   [24, 70, 38, 0]]

private theorem leaves56_6_4_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_4 = true := by
  decide +kernel

private def block56_6_4_5 : List (List Nat) :=
  [[33, 70, 88, 0],
   [33, 88, 70, 0],
   [34, 67, 100, 0],
   [34, 70, 100, 0],
   [34, 73, 84, 0],
   [34, 76, 81, 0],
   [34, 81, 76, 0],
   [34, 84, 73, 0]]

private theorem leaves56_6_4_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_5 = true := by
  decide +kernel

private def block56_6_4_6 : List (List Nat) :=
  [[34, 100, 67, 0],
   [34, 100, 70, 0],
   [36, 26, 70, 0],
   [36, 70, 26, 0],
   [65, 38, 56, 0],
   [65, 56, 38, 0],
   [66, 35, 100, 0],
   [66, 38, 100, 0]]

private theorem leaves56_6_4_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_6 = true := by
  decide +kernel

private def block56_6_4_7 : List (List Nat) :=
  [[66, 41, 52, 0],
   [66, 44, 49, 0],
   [66, 49, 44, 0],
   [66, 52, 41, 0],
   [66, 100, 35, 0],
   [66, 100, 38, 0],
   [68, 26, 38, 0],
   [68, 38, 26, 0]]

private theorem leaves56_6_4_7 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_7 = true := by
  decide +kernel

private def block56_6_4_8 : List (List Nat) :=
  [[96, 11, 22, 0],
   [96, 14, 19, 0],
   [96, 14, 22, 0],
   [96, 19, 14, 0],
   [96, 22, 11, 0],
   [96, 22, 14, 0],
   [96, 35, 67, 0],
   [96, 35, 70, 0]]

private theorem leaves56_6_4_8 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_8 = true := by
  decide +kernel

private def block56_6_4_9 : List (List Nat) :=
  [[96, 38, 67, 0],
   [96, 38, 70, 0],
   [96, 67, 35, 0],
   [96, 67, 38, 0],
   [96, 70, 35, 0],
   [96, 70, 38, 0]]

private theorem leaves56_6_4_9 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_4_9 = true := by
  decide +kernel

private def catalogue56_6_4 : List (List Nat) :=
  block56_6_4_0 ++ block56_6_4_1 ++ block56_6_4_2 ++ block56_6_4_3 ++ block56_6_4_4 ++ block56_6_4_5 ++ block56_6_4_6 ++ block56_6_4_7 ++ block56_6_4_8 ++ block56_6_4_9

private theorem coverage56_6_4 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_4) [2, 3, 3, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_4`. -/
abbrev exactTwelveAtlasRows56_6_4 := catalogue56_6_4

theorem exactTwelveAtlasCoverage56_6_4 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_4) [2, 3, 3, 0] = true :=
  coverage56_6_4

theorem width56_6_4 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 3, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_4 coverage56_6_4
  simp only [catalogue56_6_4, checkedLeaves_append, Bool.and_true, leaves56_6_4_0, leaves56_6_4_1, leaves56_6_4_2, leaves56_6_4_3, leaves56_6_4_4, leaves56_6_4_5, leaves56_6_4_6, leaves56_6_4_7, leaves56_6_4_8, leaves56_6_4_9]

end Erdos151.Order67.TenResidueRooted
