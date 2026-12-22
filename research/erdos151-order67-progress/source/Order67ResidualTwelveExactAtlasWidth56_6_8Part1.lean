import Order67ResidualTwelveExactAtlasData
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel4

/-! Checked exit and isomorphism witnesses for an exact width case. -/
namespace Erdos151.Order67.TwelveAtlasWidth56_6_8

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[6]?.getD #[]

def part4 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[37, 70, 24, 0], .iso 7 #[3, 10, 9, 0, 4, 8, 7, 11, 1, 2, 6, 5]⟩,
  ⟨[38, 26, 68, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 56, 65, 0], .iso 0 #[4, 10, 8, 0, 5, 9, 3, 1, 6, 7, 11, 2]⟩,
  ⟨[38, 67, 96, 0], .degree (some (.inr 3))⟩,
  ⟨[38, 69, 24, 0], .iso 7 #[1, 8, 11, 0, 2, 9, 6, 10, 3, 4, 5, 7]⟩,
  ⟨[38, 70, 24, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 70, 96, 0], .degree (some (.inr 3))⟩,
  ⟨[38, 100, 66, 0], .degree (some (.inr 3))⟩]

theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part5 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[41, 52, 66, 0], .iso 5 #[5, 10, 8, 0, 6, 9, 1, 2, 4, 7, 11, 3]⟩,
  ⟨[41, 74, 20, 0], .iso 5 #[5, 10, 8, 0, 6, 9, 2, 1, 11, 3, 4, 7]⟩,
  ⟨[42, 73, 20, 0], .iso 5 #[5, 8, 10, 0, 6, 9, 2, 1, 11, 3, 7, 4]⟩,
  ⟨[44, 49, 66, 0], .iso 5 #[5, 8, 10, 0, 6, 9, 1, 2, 7, 4, 11, 3]⟩,
  ⟨[49, 44, 66, 0], .iso 5 #[5, 10, 8, 0, 6, 9, 1, 2, 7, 4, 11, 3]⟩,
  ⟨[49, 82, 12, 0], .iso 5 #[5, 10, 8, 0, 6, 9, 2, 1, 3, 11, 4, 7]⟩,
  ⟨[50, 81, 12, 0], .iso 5 #[5, 8, 10, 0, 6, 9, 2, 1, 3, 11, 7, 4]⟩,
  ⟨[52, 41, 66, 0], .iso 5 #[5, 8, 10, 0, 6, 9, 1, 2, 4, 7, 11, 3]⟩]

theorem part5Checked :
    part5.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part6 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[56, 38, 65, 0], .iso 0 #[4, 8, 10, 0, 5, 9, 3, 1, 6, 7, 11, 2]⟩,
  ⟨[67, 35, 96, 0], .degree (some (.inr 2))⟩,
  ⟨[67, 38, 96, 0], .degree (some (.inr 3))⟩,
  ⟨[67, 100, 34, 0], .degree (some (.inr 3))⟩,
  ⟨[69, 38, 24, 0], .iso 7 #[3, 10, 9, 0, 4, 8, 7, 11, 1, 2, 5, 6]⟩,
  ⟨[70, 26, 36, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 35, 96, 0], .degree (some (.inr 3))⟩,
  ⟨[70, 37, 24, 0], .iso 7 #[1, 8, 11, 0, 2, 9, 6, 10, 3, 4, 7, 5]⟩]

theorem part6Checked :
    part6.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part7 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[70, 38, 24, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 38, 96, 0], .degree (some (.inr 3))⟩,
  ⟨[70, 88, 33, 0], .iso 0 #[4, 10, 8, 0, 5, 9, 3, 1, 6, 7, 2, 11]⟩,
  ⟨[70, 100, 34, 0], .degree (some (.inr 3))⟩,
  ⟨[73, 42, 20, 0], .iso 5 #[5, 10, 8, 0, 6, 9, 2, 1, 11, 3, 7, 4]⟩,
  ⟨[73, 84, 34, 0], .iso 5 #[5, 10, 8, 0, 6, 9, 1, 2, 4, 7, 3, 11]⟩,
  ⟨[74, 41, 20, 0], .iso 5 #[5, 8, 10, 0, 6, 9, 2, 1, 11, 3, 4, 7]⟩,
  ⟨[76, 81, 34, 0], .iso 5 #[5, 8, 10, 0, 6, 9, 1, 2, 7, 4, 3, 11]⟩]

theorem part7Checked :
    part7.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

end Erdos151.Order67.TwelveAtlasWidth56_6_8
