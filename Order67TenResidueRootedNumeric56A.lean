import Order67TenResidueRootedNumericDegreeFourBase

/-! Exact completion checks for one block of degree-four outside representative 56. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def block56_1_0_0 : List (List Nat) :=
  [[14, 22, 24, 96],
   [14, 22, 96, 24],
   [14, 100, 18, 18],
   [22, 14, 24, 96],
   [22, 14, 96, 24],
   [22, 100, 10, 10],
   [26, 38, 68, 68],
   [26, 70, 36, 36]]

private theorem leaves56_1_0_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) block56_1_0_0 = true := by
  decide +kernel

private def block56_1_0_1 : List (List Nat) :=
  [[38, 26, 68, 68],
   [38, 70, 24, 96],
   [38, 70, 96, 24],
   [70, 26, 36, 36],
   [70, 38, 24, 96],
   [70, 38, 96, 24],
   [100, 14, 18, 18],
   [100, 22, 10, 10]]

private theorem leaves56_1_0_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) block56_1_0_1 = true := by
  decide +kernel

private def catalogue56_1_0 : List (List Nat) :=
  block56_1_0_0 ++ block56_1_0_1

private theorem coverage56_1_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[1]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_1_0) [3, 3, 2, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_1_0`. -/
abbrev exactTwelveAtlasRows56_1_0 := catalogue56_1_0

theorem exactTwelveAtlasCoverage56_1_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[1]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_1_0) [3, 3, 2, 2] = true :=
  coverage56_1_0

theorem width56_1_0 :
    checkAt 56 1 packedCommon56 packedTouching56 [3, 3, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_1_0 coverage56_1_0
  simp only [catalogue56_1_0, checkedLeaves_append, Bool.and_true, leaves56_1_0_0, leaves56_1_0_1]

private def catalogue56_2_0 : List (List Nat) :=
  []

private theorem coverage56_2_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_2_0) [3, 2, 2, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_2_0`. -/
abbrev exactTwelveAtlasRows56_2_0 := catalogue56_2_0

theorem exactTwelveAtlasCoverage56_2_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_2_0) [3, 2, 2, 2] = true :=
  coverage56_2_0

theorem width56_2_0 :
    checkAt 56 2 packedCommon56 packedTouching56 [3, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_2_0 coverage56_2_0
  rfl

private def block56_2_1_0 : List (List Nat) :=
  [[13, 20, 26, 16],
   [13, 24, 21, 16],
   [13, 24, 22, 16],
   [14, 17, 104, 16],
   [14, 18, 100, 16],
   [14, 20, 26, 16],
   [14, 24, 21, 16],
   [14, 24, 22, 16]]

private theorem leaves56_2_1_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_0 = true := by
  decide +kernel

private def block56_2_1_1 : List (List Nat) :=
  [[14, 96, 19, 16],
   [14, 96, 22, 16],
   [21, 12, 26, 8],
   [21, 24, 13, 8],
   [21, 24, 14, 8],
   [22, 9, 112, 8],
   [22, 10, 100, 8],
   [22, 12, 26, 8]]

private theorem leaves56_2_1_1 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_1 = true := by
  decide +kernel

private def block56_2_1_2 : List (List Nat) :=
  [[22, 24, 13, 8],
   [22, 24, 14, 8],
   [22, 96, 11, 8],
   [22, 96, 14, 8],
   [26, 6, 100, 4],
   [26, 12, 21, 4],
   [26, 12, 22, 4],
   [26, 20, 13, 4]]

private theorem leaves56_2_1_2 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_2 = true := by
  decide +kernel

private def block56_2_1_3 : List (List Nat) :=
  [[26, 20, 14, 4],
   [26, 36, 70, 4],
   [26, 68, 38, 4],
   [35, 66, 100, 64],
   [35, 96, 67, 64],
   [35, 96, 70, 64],
   [38, 24, 69, 64],
   [38, 24, 70, 64]]

private theorem leaves56_2_1_3 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_3 = true := by
  decide +kernel

private def block56_2_1_4 : List (List Nat) :=
  [[38, 65, 56, 64],
   [38, 66, 100, 64],
   [38, 68, 26, 64],
   [38, 96, 67, 64],
   [38, 96, 70, 64],
   [67, 34, 100, 32],
   [67, 96, 35, 32],
   [67, 96, 38, 32]]

private theorem leaves56_2_1_4 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_4 = true := by
  decide +kernel

private def block56_2_1_5 : List (List Nat) :=
  [[70, 24, 37, 32],
   [70, 24, 38, 32],
   [70, 33, 88, 32],
   [70, 34, 100, 32],
   [70, 36, 26, 32],
   [70, 96, 35, 32],
   [70, 96, 38, 32],
   [100, 6, 26, 2]]

private theorem leaves56_2_1_5 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_5 = true := by
  decide +kernel

private def block56_2_1_6 : List (List Nat) :=
  [[100, 10, 22, 2],
   [100, 18, 14, 2],
   [100, 34, 67, 2],
   [100, 34, 70, 2],
   [100, 66, 35, 2],
   [100, 66, 38, 2]]

private theorem leaves56_2_1_6 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) block56_2_1_6 = true := by
  decide +kernel

private def catalogue56_2_1 : List (List Nat) :=
  block56_2_1_0 ++ block56_2_1_1 ++ block56_2_1_2 ++ block56_2_1_3 ++ block56_2_1_4 ++ block56_2_1_5 ++ block56_2_1_6

private theorem coverage56_2_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_2_1) [3, 2, 3, 1] = true := by
  decide +kernel

/-- The already checked row catalogue for the exact `(56,2,1)` cut. -/
abbrev exactTwelveAtlasRows56_2_1 := catalogue56_2_1

theorem exactTwelveAtlasCoverage56_2_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_2_1) [3, 2, 3, 1] = true :=
  coverage56_2_1

theorem width56_2_1 :
    checkAt 56 2 packedCommon56 packedTouching56 [3, 2, 3, 1] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_2_1 coverage56_2_1
  simp only [catalogue56_2_1, checkedLeaves_append, Bool.and_true, leaves56_2_1_0, leaves56_2_1_1, leaves56_2_1_2, leaves56_2_1_3, leaves56_2_1_4, leaves56_2_1_5, leaves56_2_1_6]

private def block56_3_0_0 : List (List Nat) :=
  [[10, 10, 20, 100],
   [18, 18, 12, 100],
   [36, 36, 66, 26],
   [68, 68, 34, 26]]

private theorem leaves56_3_0_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block56_3_0_0 = true := by
  decide +kernel

private def catalogue56_3_0 : List (List Nat) :=
  block56_3_0_0

private theorem coverage56_3_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_3_0) [2, 2, 2, 3] = true := by
  decide +kernel

/-- The already checked row catalogue for the exact `(56,3,0)` cut. -/
abbrev exactTwelveAtlasRows56_3_0 := catalogue56_3_0

theorem exactTwelveAtlasCoverage56_3_0 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_3_0) [2, 2, 2, 3] = true :=
  coverage56_3_0

theorem width56_3_0 :
    checkAt 56 3 packedCommon56 packedTouching56 [2, 2, 2, 3] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_3_0 coverage56_3_0
  simp only [catalogue56_3_0, leaves56_3_0_0]

private def block56_3_1_0 : List (List Nat) :=
  [[10, 10, 100, 20],
   [18, 18, 100, 12],
   [36, 36, 26, 66],
   [68, 68, 26, 34]]

private theorem leaves56_3_1_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block56_3_1_0 = true := by
  decide +kernel

private def catalogue56_3_1 : List (List Nat) :=
  block56_3_1_0

private theorem coverage56_3_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_3_1) [2, 2, 3, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_3_1`. -/
abbrev exactTwelveAtlasRows56_3_1 := catalogue56_3_1

theorem exactTwelveAtlasCoverage56_3_1 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_3_1) [2, 2, 3, 2] = true :=
  coverage56_3_1

theorem width56_3_1 :
    checkAt 56 3 packedCommon56 packedTouching56 [2, 2, 3, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_3_1 coverage56_3_1
  simp only [catalogue56_3_1, leaves56_3_1_0]

private def block56_3_2_0 : List (List Nat) :=
  [[12, 100, 18, 18],
   [20, 100, 10, 10],
   [34, 26, 68, 68],
   [66, 26, 36, 36]]

private theorem leaves56_3_2_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block56_3_2_0 = true := by
  decide +kernel

private def catalogue56_3_2 : List (List Nat) :=
  block56_3_2_0

private theorem coverage56_3_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_3_2) [2, 3, 2, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_3_2`. -/
abbrev exactTwelveAtlasRows56_3_2 := catalogue56_3_2

theorem exactTwelveAtlasCoverage56_3_2 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_3_2) [2, 3, 2, 2] = true :=
  coverage56_3_2

theorem width56_3_2 :
    checkAt 56 3 packedCommon56 packedTouching56 [2, 3, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_3_2 coverage56_3_2
  simp only [catalogue56_3_2, leaves56_3_2_0]

private def block56_3_3_0 : List (List Nat) :=
  [[26, 34, 68, 68],
   [26, 66, 36, 36],
   [100, 12, 18, 18],
   [100, 20, 10, 10]]

private theorem leaves56_3_3_0 :
    checkedLeaves 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) block56_3_3_0 = true := by
  decide +kernel

private def catalogue56_3_3 : List (List Nat) :=
  block56_3_3_0

private theorem coverage56_3_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 catalogue56_3_3) [3, 2, 2, 2] = true := by
  decide +kernel

/-- The already checked row catalogue for exact width case `56_3_3`. -/
abbrev exactTwelveAtlasRows56_3_3 := catalogue56_3_3

theorem exactTwelveAtlasCoverage56_3_3 :
    checkWidth 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[])
      packedCommon56 packedTouching56 (inCatalogue 4 exactTwelveAtlasRows56_3_3) [3, 2, 2, 2] = true :=
  coverage56_3_3

theorem width56_3_3 :
    checkAt 56 3 packedCommon56 packedTouching56 [3, 2, 2, 2] = true := by
  apply checkWidth_of_catalogue _ _ _ _ _ _ _ catalogue56_3_3 coverage56_3_3
  simp only [catalogue56_3_3, leaves56_3_3_0]

end Erdos151.Order67.TenResidueRooted
