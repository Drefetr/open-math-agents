import Order67TenResidueRootedNumericDegreeFourBase

/-! Exact completion checks for one block of degree-four outside representative 56. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def block56_2_2_0 : List (List Nat) :=
  [[13, 21, 24, 16],
   [13, 22, 24, 16],
   [13, 26, 20, 16],
   [14, 19, 96, 16],
   [14, 21, 24, 16],
   [14, 22, 24, 16],
   [14, 22, 96, 16],
   [14, 26, 20, 16]]

private theorem leaves56_2_2_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_0 = true := by
  decide +kernel

private def block56_2_2_1 : List (List Nat) :=
  [[14, 100, 18, 16],
   [14, 104, 17, 16],
   [21, 13, 24, 8],
   [21, 14, 24, 8],
   [21, 26, 12, 8],
   [22, 11, 96, 8],
   [22, 13, 24, 8],
   [22, 14, 24, 8]]

private theorem leaves56_2_2_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_1 = true := by
  decide +kernel

private def block56_2_2_2 : List (List Nat) :=
  [[22, 14, 96, 8],
   [22, 26, 12, 8],
   [22, 100, 10, 8],
   [22, 112, 9, 8],
   [26, 13, 20, 4],
   [26, 14, 20, 4],
   [26, 21, 12, 4],
   [26, 22, 12, 4]]

private theorem leaves56_2_2_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_2 = true := by
  decide +kernel

private def block56_2_2_3 : List (List Nat) :=
  [[26, 38, 68, 4],
   [26, 70, 36, 4],
   [26, 100, 6, 4],
   [35, 67, 96, 64],
   [35, 70, 96, 64],
   [35, 100, 66, 64],
   [38, 26, 68, 64],
   [38, 56, 65, 64]]

private theorem leaves56_2_2_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_3 = true := by
  decide +kernel

private def block56_2_2_4 : List (List Nat) :=
  [[38, 67, 96, 64],
   [38, 69, 24, 64],
   [38, 70, 24, 64],
   [38, 70, 96, 64],
   [38, 100, 66, 64],
   [67, 35, 96, 32],
   [67, 38, 96, 32],
   [67, 100, 34, 32]]

private theorem leaves56_2_2_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_4 = true := by
  decide +kernel

private def block56_2_2_5 : List (List Nat) :=
  [[70, 26, 36, 32],
   [70, 35, 96, 32],
   [70, 37, 24, 32],
   [70, 38, 24, 32],
   [70, 38, 96, 32],
   [70, 88, 33, 32],
   [70, 100, 34, 32],
   [100, 14, 18, 2]]

private theorem leaves56_2_2_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_5 = true := by
  decide +kernel

private def block56_2_2_6 : List (List Nat) :=
  [[100, 22, 10, 2],
   [100, 26, 6, 2],
   [100, 35, 66, 2],
   [100, 38, 66, 2],
   [100, 67, 34, 2],
   [100, 70, 34, 2]]

private theorem leaves56_2_2_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_2_6 = true := by
  decide +kernel

private def catalogue56_2_2 : List (List Nat) :=
  block56_2_2_0 ++ block56_2_2_1 ++ block56_2_2_2 ++ block56_2_2_3 ++ block56_2_2_4 ++ block56_2_2_5 ++ block56_2_2_6

private theorem coverage56_2_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_2_2) [3, 3, 2, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_2_2`. -/
abbrev exactTwelveAtlasRows56_2_2 := catalogue56_2_2

theorem exactTwelveAtlasCoverage56_2_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_2_2) [3, 3, 2, 1] = true :=
  coverage56_2_2

theorem width56_2_2 :
    checkAt 56 2 packedCommon56 packedTouching56 [3, 3, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_2_2 coverage56_2_2
  simp only [catalogue56_2_2, checkedLeaves_append, Bool.and_true, leaves56_2_2_0, leaves56_2_2_1, leaves56_2_2_2, leaves56_2_2_3, leaves56_2_2_4, leaves56_2_2_5, leaves56_2_2_6]

private def catalogue56_2_3 : List (List Nat) :=
  []

private theorem coverage56_2_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_2_3) [4, 2, 2, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_2_3`. -/
abbrev exactTwelveAtlasRows56_2_3 := catalogue56_2_3

theorem exactTwelveAtlasCoverage56_2_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_2_3) [4, 2, 2, 1] = true :=
  coverage56_2_3

theorem width56_2_3 :
    checkAt 56 2 packedCommon56 packedTouching56 [4, 2, 2, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_2_3 coverage56_2_3
  rfl

private def block56_4_0_0 : List (List Nat) :=
  [[6, 24, 5, 96],
   [6, 96, 3, 24],
   [24, 6, 96, 5],
   [96, 6, 24, 3]]

private theorem leaves56_4_0_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_0_0 = true := by
  decide +kernel

private def catalogue56_4_0 : List (List Nat) :=
  block56_4_0_0

private theorem coverage56_4_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_4_0) [2, 2, 2, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_4_0`. -/
abbrev exactTwelveAtlasRows56_4_0 := catalogue56_4_0

theorem exactTwelveAtlasCoverage56_4_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_4_0) [2, 2, 2, 2] = true :=
  coverage56_4_0

theorem width56_4_0 :
    checkAt 56 4 packedCommon56 packedTouching56 [2, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_4_0 coverage56_4_0
  simp only [catalogue56_4_0, leaves56_4_0_0]

private def block56_4_1_0 : List (List Nat) :=
  [[6, 26, 4, 96],
   [6, 100, 2, 24],
   [10, 100, 2, 20],
   [12, 21, 8, 18],
   [12, 22, 8, 17],
   [12, 22, 8, 18],
   [12, 26, 4, 17],
   [12, 26, 4, 18]]

private theorem leaves56_4_1_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_0 = true := by
  decide +kernel

private def block56_4_1_1 : List (List Nat) :=
  [[18, 100, 2, 12],
   [20, 13, 16, 10],
   [20, 14, 16, 9],
   [20, 14, 16, 10],
   [20, 26, 4, 9],
   [20, 26, 4, 10],
   [24, 13, 16, 5],
   [24, 13, 16, 6]]

private theorem leaves56_4_1_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_1 = true := by
  decide +kernel

private def block56_4_1_2 : List (List Nat) :=
  [[24, 14, 16, 5],
   [24, 21, 8, 5],
   [24, 21, 8, 6],
   [24, 22, 8, 5],
   [24, 38, 64, 5],
   [24, 70, 32, 5],
   [34, 67, 32, 68],
   [34, 70, 32, 65]]

private theorem leaves56_4_1_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_2 = true := by
  decide +kernel

private def block56_4_1_3 : List (List Nat) :=
  [[34, 70, 32, 68],
   [34, 100, 2, 65],
   [34, 100, 2, 68],
   [36, 26, 4, 66],
   [66, 35, 64, 36],
   [66, 38, 64, 33],
   [66, 38, 64, 36],
   [66, 100, 2, 33]]

private theorem leaves56_4_1_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_3 = true := by
  decide +kernel

private def block56_4_1_4 : List (List Nat) :=
  [[66, 100, 2, 36],
   [68, 26, 4, 34],
   [96, 14, 16, 3],
   [96, 22, 8, 3],
   [96, 35, 64, 3],
   [96, 35, 64, 6],
   [96, 38, 64, 3],
   [96, 67, 32, 3]]

private theorem leaves56_4_1_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_4 = true := by
  decide +kernel

private def block56_4_1_5 : List (List Nat) :=
  [[96, 67, 32, 6],
   [96, 70, 32, 3]]

private theorem leaves56_4_1_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) block56_4_1_5 = true := by
  decide +kernel

private def catalogue56_4_1 : List (List Nat) :=
  block56_4_1_0 ++ block56_4_1_1 ++ block56_4_1_2 ++ block56_4_1_3 ++ block56_4_1_4 ++ block56_4_1_5

private theorem coverage56_4_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_4_1) [2, 3, 1, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_4_1`. -/
abbrev exactTwelveAtlasRows56_4_1 := catalogue56_4_1

theorem exactTwelveAtlasCoverage56_4_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_4_1) [2, 3, 1, 2] = true :=
  coverage56_4_1

theorem width56_4_1 :
    checkAt 56 4 packedCommon56 packedTouching56 [2, 3, 1, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_4_1 coverage56_4_1
  simp only [catalogue56_4_1, checkedLeaves_append, Bool.and_true, leaves56_4_1_0, leaves56_4_1_1, leaves56_4_1_2, leaves56_4_1_3, leaves56_4_1_4, leaves56_4_1_5]

end Erdos151.Order67.TenResidueRooted
