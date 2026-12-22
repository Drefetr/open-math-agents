import Order67TenResidueRootedNumericDegreeFourBase

/-! Exact completion checks for one block of degree-four outside representative 56. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def block56_4_2_0 : List (List Nat) :=
  [[13, 20, 10, 16],
   [13, 24, 5, 16],
   [13, 24, 6, 16],
   [14, 20, 9, 16],
   [14, 20, 10, 16],
   [14, 24, 5, 16],
   [14, 96, 3, 16],
   [21, 12, 18, 8]]

private theorem leaves56_4_2_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_0 = true := by
  decide +kernel

private def block56_4_2_1 : List (List Nat) :=
  [[21, 24, 5, 8],
   [21, 24, 6, 8],
   [22, 12, 17, 8],
   [22, 12, 18, 8],
   [22, 24, 5, 8],
   [22, 96, 3, 8],
   [26, 6, 96, 4],
   [26, 12, 17, 4]]

private theorem leaves56_4_2_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_1 = true := by
  decide +kernel

private def block56_4_2_2 : List (List Nat) :=
  [[26, 12, 18, 4],
   [26, 20, 9, 4],
   [26, 20, 10, 4],
   [26, 36, 66, 4],
   [26, 68, 34, 4],
   [35, 66, 36, 64],
   [35, 96, 3, 64],
   [35, 96, 6, 64]]

private theorem leaves56_4_2_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_2 = true := by
  decide +kernel

private def block56_4_2_3 : List (List Nat) :=
  [[38, 24, 5, 64],
   [38, 66, 33, 64],
   [38, 66, 36, 64],
   [38, 96, 3, 64],
   [67, 34, 68, 32],
   [67, 96, 3, 32],
   [67, 96, 6, 32],
   [70, 24, 5, 32]]

private theorem leaves56_4_2_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_3 = true := by
  decide +kernel

private def block56_4_2_4 : List (List Nat) :=
  [[70, 34, 65, 32],
   [70, 34, 68, 32],
   [70, 96, 3, 32],
   [100, 6, 24, 2],
   [100, 10, 20, 2],
   [100, 18, 12, 2],
   [100, 34, 65, 2],
   [100, 34, 68, 2]]

private theorem leaves56_4_2_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_4 = true := by
  decide +kernel

private def block56_4_2_5 : List (List Nat) :=
  [[100, 66, 33, 2],
   [100, 66, 36, 2]]

private theorem leaves56_4_2_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_2_5 = true := by
  decide +kernel

private def catalogue56_4_2 : List (List Nat) :=
  block56_4_2_0 ++ block56_4_2_1 ++ block56_4_2_2 ++ block56_4_2_3 ++ block56_4_2_4 ++ block56_4_2_5

private theorem coverage56_4_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_4_2) [3, 2, 2, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_4_2`. -/
abbrev exactTwelveAtlasRows56_4_2 := catalogue56_4_2

theorem exactTwelveAtlasCoverage56_4_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_4_2) [3, 2, 2, 1] = true :=
  coverage56_4_2

theorem width56_4_2 :
    checkAt 56 4 packedCommon56 packedTouching56 [3, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_4_2 coverage56_4_2
  simp only [catalogue56_4_2, checkedLeaves_append, Bool.and_true, leaves56_4_2_0, leaves56_4_2_1, leaves56_4_2_2, leaves56_4_2_3, leaves56_4_2_4, leaves56_4_2_5]

private def block56_4_3_0 : List (List Nat) :=
  [[13, 21, 8, 16],
   [13, 22, 8, 16],
   [13, 26, 4, 16],
   [14, 21, 8, 16],
   [14, 22, 8, 16],
   [14, 26, 4, 16],
   [14, 100, 2, 16],
   [21, 13, 16, 8]]

private theorem leaves56_4_3_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_0 = true := by
  decide +kernel

private def block56_4_3_1 : List (List Nat) :=
  [[21, 14, 16, 8],
   [21, 26, 4, 8],
   [22, 13, 16, 8],
   [22, 14, 16, 8],
   [22, 26, 4, 8],
   [22, 100, 2, 8],
   [26, 13, 16, 4],
   [26, 14, 16, 4]]

private theorem leaves56_4_3_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_1 = true := by
  decide +kernel

private def block56_4_3_2 : List (List Nat) :=
  [[26, 21, 8, 4],
   [26, 22, 8, 4],
   [26, 38, 64, 4],
   [26, 70, 32, 4],
   [26, 100, 2, 4],
   [35, 67, 32, 64],
   [35, 70, 32, 64],
   [35, 100, 2, 64]]

private theorem leaves56_4_3_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_2 = true := by
  decide +kernel

private def block56_4_3_3 : List (List Nat) :=
  [[38, 26, 4, 64],
   [38, 67, 32, 64],
   [38, 70, 32, 64],
   [38, 100, 2, 64],
   [67, 35, 64, 32],
   [67, 38, 64, 32],
   [67, 100, 2, 32],
   [70, 26, 4, 32]]

private theorem leaves56_4_3_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_3 = true := by
  decide +kernel

private def block56_4_3_4 : List (List Nat) :=
  [[70, 35, 64, 32],
   [70, 38, 64, 32],
   [70, 100, 2, 32],
   [100, 14, 16, 2],
   [100, 22, 8, 2],
   [100, 26, 4, 2],
   [100, 35, 64, 2],
   [100, 38, 64, 2]]

private theorem leaves56_4_3_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_4 = true := by
  decide +kernel

private def block56_4_3_5 : List (List Nat) :=
  [[100, 67, 32, 2],
   [100, 70, 32, 2]]

private theorem leaves56_4_3_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_3_5 = true := by
  decide +kernel

private def catalogue56_4_3 : List (List Nat) :=
  block56_4_3_0 ++ block56_4_3_1 ++ block56_4_3_2 ++ block56_4_3_3 ++ block56_4_3_4 ++ block56_4_3_5

private theorem coverage56_4_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_4_3) [3, 3, 1, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_4_3`. -/
abbrev exactTwelveAtlasRows56_4_3 := catalogue56_4_3

theorem exactTwelveAtlasCoverage56_4_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_4_3) [3, 3, 1, 1] = true :=
  coverage56_4_3

theorem width56_4_3 :
    checkAt 56 4 packedCommon56 packedTouching56 [3, 3, 1, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_4_3 coverage56_4_3
  simp only [catalogue56_4_3, checkedLeaves_append, Bool.and_true, leaves56_4_3_0, leaves56_4_3_1, leaves56_4_3_2, leaves56_4_3_3, leaves56_4_3_4, leaves56_4_3_5]

end Erdos151.Order67.TenResidueRooted
