import Order67TenResidueRootedNumericDegreeFourBase

/-! Exact completion checks for one block of degree-four outside representative 56. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def block56_6_8_0 : List (List Nat) :=
  [[11, 22, 96, 0],
   [13, 21, 24, 0],
   [13, 22, 24, 0],
   [13, 26, 20, 0],
   [14, 19, 96, 0],
   [14, 21, 24, 0],
   [14, 22, 24, 0],
   [14, 22, 96, 0]]

private theorem leaves56_6_8_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_0 = true := by
  decide +kernel

private def block56_6_8_1 : List (List Nat) :=
  [[14, 26, 20, 0],
   [14, 100, 18, 0],
   [14, 104, 17, 0],
   [19, 14, 96, 0],
   [21, 13, 24, 0],
   [21, 14, 24, 0],
   [21, 26, 12, 0],
   [22, 11, 96, 0]]

private theorem leaves56_6_8_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_1 = true := by
  decide +kernel

private def block56_6_8_2 : List (List Nat) :=
  [[22, 13, 24, 0],
   [22, 14, 24, 0],
   [22, 14, 96, 0],
   [22, 26, 12, 0],
   [22, 100, 10, 0],
   [22, 112, 9, 0],
   [26, 13, 20, 0],
   [26, 14, 20, 0]]

private theorem leaves56_6_8_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_2 = true := by
  decide +kernel

private def block56_6_8_3 : List (List Nat) :=
  [[26, 21, 12, 0],
   [26, 22, 12, 0],
   [26, 38, 68, 0],
   [26, 70, 36, 0],
   [26, 100, 6, 0],
   [35, 67, 96, 0],
   [35, 70, 96, 0],
   [35, 100, 66, 0]]

private theorem leaves56_6_8_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_3 = true := by
  decide +kernel

private def block56_6_8_4 : List (List Nat) :=
  [[37, 70, 24, 0],
   [38, 26, 68, 0],
   [38, 56, 65, 0],
   [38, 67, 96, 0],
   [38, 69, 24, 0],
   [38, 70, 24, 0],
   [38, 70, 96, 0],
   [38, 100, 66, 0]]

private theorem leaves56_6_8_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_4 = true := by
  decide +kernel

private def block56_6_8_5 : List (List Nat) :=
  [[41, 52, 66, 0],
   [41, 74, 20, 0],
   [42, 73, 20, 0],
   [44, 49, 66, 0],
   [49, 44, 66, 0],
   [49, 82, 12, 0],
   [50, 81, 12, 0],
   [52, 41, 66, 0]]

private theorem leaves56_6_8_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_5 = true := by
  decide +kernel

private def block56_6_8_6 : List (List Nat) :=
  [[56, 38, 65, 0],
   [67, 35, 96, 0],
   [67, 38, 96, 0],
   [67, 100, 34, 0],
   [69, 38, 24, 0],
   [70, 26, 36, 0],
   [70, 35, 96, 0],
   [70, 37, 24, 0]]

private theorem leaves56_6_8_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_6 = true := by
  decide +kernel

private def block56_6_8_7 : List (List Nat) :=
  [[70, 38, 24, 0],
   [70, 38, 96, 0],
   [70, 88, 33, 0],
   [70, 100, 34, 0],
   [73, 42, 20, 0],
   [73, 84, 34, 0],
   [74, 41, 20, 0],
   [76, 81, 34, 0]]

private theorem leaves56_6_8_7 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_7 = true := by
  decide +kernel

private def block56_6_8_8 : List (List Nat) :=
  [[81, 50, 12, 0],
   [81, 76, 34, 0],
   [82, 49, 12, 0],
   [84, 73, 34, 0],
   [88, 70, 33, 0],
   [100, 14, 18, 0],
   [100, 22, 10, 0],
   [100, 26, 6, 0]]

private theorem leaves56_6_8_8 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_8 = true := by
  decide +kernel

private def block56_6_8_9 : List (List Nat) :=
  [[100, 35, 66, 0],
   [100, 38, 66, 0],
   [100, 67, 34, 0],
   [100, 70, 34, 0],
   [104, 14, 17, 0],
   [112, 22, 9, 0]]

private theorem leaves56_6_8_9 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) block56_6_8_9 = true := by
  decide +kernel

private def catalogue56_6_8 : List (List Nat) :=
  block56_6_8_0 ++ block56_6_8_1 ++ block56_6_8_2 ++ block56_6_8_3 ++ block56_6_8_4 ++ block56_6_8_5 ++ block56_6_8_6 ++ block56_6_8_7 ++ block56_6_8_8 ++ block56_6_8_9

private theorem coverage56_6_8 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_8) [3, 3, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_8`. -/
abbrev exactTwelveAtlasRows56_6_8 := catalogue56_6_8

theorem exactTwelveAtlasCoverage56_6_8 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_8) [3, 3, 2, 0] = true :=
  coverage56_6_8

theorem width56_6_8 :
    checkAt 56 6 packedCommon56 packedTouching56 [3, 3, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_8 coverage56_6_8
  simp only [catalogue56_6_8, checkedLeaves_append, Bool.and_true, leaves56_6_8_0, leaves56_6_8_1, leaves56_6_8_2, leaves56_6_8_3, leaves56_6_8_4, leaves56_6_8_5, leaves56_6_8_6, leaves56_6_8_7, leaves56_6_8_8, leaves56_6_8_9]

private def catalogue56_6_9 : List (List Nat) :=
  []

private theorem coverage56_6_9 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_6_9) [4, 2, 2, 0] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_6_9`. -/
abbrev exactTwelveAtlasRows56_6_9 := catalogue56_6_9

theorem exactTwelveAtlasCoverage56_6_9 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_6_9) [4, 2, 2, 0] = true :=
  coverage56_6_9

theorem width56_6_9 :
    checkAt 56 6 packedCommon56 packedTouching56 [4, 2, 2, 0] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_6_9 coverage56_6_9
  rfl

end Erdos151.Order67.TenResidueRooted
