import Order67TenResidueRootedNumericDegreeFourBase

/-! Exact completion checks for one block of degree-four outside representative 56. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def catalogue56_6_5 : List (List Nat) :=
  []

private theorem coverage56_6_5 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_5) [2, 4, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_5`. -/
abbrev exactTwelveAtlasRows56_6_5 := catalogue56_6_5

theorem exactTwelveAtlasCoverage56_6_5 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_5) [2, 4, 2, 0] = true :=
  coverage56_6_5

theorem width56_6_5 :
    checkAt 56 6 packedCommon56 packedTouching56 [2, 4, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_5 coverage56_6_5
  rfl

private def catalogue56_6_6 : List (List Nat) :=
  []

private theorem coverage56_6_6 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_6) [3, 2, 2, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_6`. -/
abbrev exactTwelveAtlasRows56_6_6 := catalogue56_6_6

theorem exactTwelveAtlasCoverage56_6_6 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_6) [3, 2, 2, 1] = true :=
  coverage56_6_6

theorem width56_6_6 :
    checkAt 56 6 packedCommon56 packedTouching56 [3, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_6 coverage56_6_6
  rfl

private def block56_6_7_0 : List (List Nat) :=
  [[11, 96, 22, 0],
   [13, 20, 26, 0],
   [13, 24, 21, 0],
   [13, 24, 22, 0],
   [14, 17, 104, 0],
   [14, 18, 100, 0],
   [14, 20, 26, 0],
   [14, 24, 21, 0]]

private theorem leaves56_6_7_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_0 = true := by
  decide +kernel

private def block56_6_7_1 : List (List Nat) :=
  [[14, 24, 22, 0],
   [14, 96, 19, 0],
   [14, 96, 22, 0],
   [19, 96, 14, 0],
   [21, 12, 26, 0],
   [21, 24, 13, 0],
   [21, 24, 14, 0],
   [22, 9, 112, 0]]

private theorem leaves56_6_7_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_1 = true := by
  decide +kernel

private def block56_6_7_2 : List (List Nat) :=
  [[22, 10, 100, 0],
   [22, 12, 26, 0],
   [22, 24, 13, 0],
   [22, 24, 14, 0],
   [22, 96, 11, 0],
   [22, 96, 14, 0],
   [26, 6, 100, 0],
   [26, 12, 21, 0]]

private theorem leaves56_6_7_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_2 = true := by
  decide +kernel

private def block56_6_7_3 : List (List Nat) :=
  [[26, 12, 22, 0],
   [26, 20, 13, 0],
   [26, 20, 14, 0],
   [26, 36, 70, 0],
   [26, 68, 38, 0],
   [35, 66, 100, 0],
   [35, 96, 67, 0],
   [35, 96, 70, 0]]

private theorem leaves56_6_7_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_3 = true := by
  decide +kernel

private def block56_6_7_4 : List (List Nat) :=
  [[37, 24, 70, 0],
   [38, 24, 69, 0],
   [38, 24, 70, 0],
   [38, 65, 56, 0],
   [38, 66, 100, 0],
   [38, 68, 26, 0],
   [38, 96, 67, 0],
   [38, 96, 70, 0]]

private theorem leaves56_6_7_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_4 = true := by
  decide +kernel

private def block56_6_7_5 : List (List Nat) :=
  [[41, 20, 74, 0],
   [41, 66, 52, 0],
   [42, 20, 73, 0],
   [44, 66, 49, 0],
   [49, 12, 82, 0],
   [49, 66, 44, 0],
   [50, 12, 81, 0],
   [52, 66, 41, 0]]

private theorem leaves56_6_7_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_5 = true := by
  decide +kernel

private def block56_6_7_6 : List (List Nat) :=
  [[56, 65, 38, 0],
   [67, 34, 100, 0],
   [67, 96, 35, 0],
   [67, 96, 38, 0],
   [69, 24, 38, 0],
   [70, 24, 37, 0],
   [70, 24, 38, 0],
   [70, 33, 88, 0]]

private theorem leaves56_6_7_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_6 = true := by
  decide +kernel

private def block56_6_7_7 : List (List Nat) :=
  [[70, 34, 100, 0],
   [70, 36, 26, 0],
   [70, 96, 35, 0],
   [70, 96, 38, 0],
   [73, 20, 42, 0],
   [73, 34, 84, 0],
   [74, 20, 41, 0],
   [76, 34, 81, 0]]

private theorem leaves56_6_7_7 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_7 = true := by
  decide +kernel

private def block56_6_7_8 : List (List Nat) :=
  [[81, 12, 50, 0],
   [81, 34, 76, 0],
   [82, 12, 49, 0],
   [84, 34, 73, 0],
   [88, 33, 70, 0],
   [100, 6, 26, 0],
   [100, 10, 22, 0],
   [100, 18, 14, 0]]

private theorem leaves56_6_7_8 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_8 = true := by
  decide +kernel

private def block56_6_7_9 : List (List Nat) :=
  [[100, 34, 67, 0],
   [100, 34, 70, 0],
   [100, 66, 35, 0],
   [100, 66, 38, 0],
   [104, 17, 14, 0],
   [112, 9, 22, 0]]

private theorem leaves56_6_7_9 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_7_9 = true := by
  decide +kernel

private def catalogue56_6_7 : List (List Nat) :=
  block56_6_7_0 ++ block56_6_7_1 ++ block56_6_7_2 ++ block56_6_7_3 ++ block56_6_7_4 ++ block56_6_7_5 ++ block56_6_7_6 ++ block56_6_7_7 ++ block56_6_7_8 ++ block56_6_7_9

private theorem coverage56_6_7 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_7) [3, 2, 3, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_7`. -/
abbrev exactTwelveAtlasRows56_6_7 := catalogue56_6_7

theorem exactTwelveAtlasCoverage56_6_7 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_7) [3, 2, 3, 0] = true :=
  coverage56_6_7

theorem width56_6_7 :
    checkAt 56 6 packedCommon56 packedTouching56 [3, 2, 3, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_7 coverage56_6_7
  simp only [catalogue56_6_7, checkedLeaves_append, Bool.and_true, leaves56_6_7_0, leaves56_6_7_1, leaves56_6_7_2, leaves56_6_7_3, leaves56_6_7_4, leaves56_6_7_5, leaves56_6_7_6, leaves56_6_7_7, leaves56_6_7_8, leaves56_6_7_9]

end Erdos151.Order67.TenResidueRooted
