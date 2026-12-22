import Order67ResidualTwelveExactAtlasData
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel4

/-! Checked exit and isomorphism witnesses for an exact width case. -/
namespace Erdos151.Order67.TwelveAtlasWidth56_6_7

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[6]?.getD #[]

def part4 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[37, 24, 70, 0], .iso 7 #[3, 10, 0, 9, 4, 8, 7, 11, 1, 2, 6, 5]⟩,
  ⟨[38, 24, 69, 0], .iso 7 #[1, 8, 0, 11, 2, 9, 6, 10, 3, 4, 5, 7]⟩,
  ⟨[38, 24, 70, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 65, 56, 0], .iso 0 #[4, 10, 0, 8, 5, 9, 3, 1, 6, 7, 11, 2]⟩,
  ⟨[38, 66, 100, 0], .degree (some (.inr 3))⟩,
  ⟨[38, 68, 26, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 96, 67, 0], .degree (some (.inr 3))⟩,
  ⟨[38, 96, 70, 0], .degree (some (.inr 3))⟩]

theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part5 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[41, 20, 74, 0], .iso 5 #[5, 10, 0, 8, 6, 9, 2, 1, 11, 3, 4, 7]⟩,
  ⟨[41, 66, 52, 0], .iso 5 #[5, 10, 0, 8, 6, 9, 1, 2, 4, 7, 11, 3]⟩,
  ⟨[42, 20, 73, 0], .iso 5 #[5, 8, 0, 10, 6, 9, 2, 1, 11, 3, 7, 4]⟩,
  ⟨[44, 66, 49, 0], .iso 5 #[5, 8, 0, 10, 6, 9, 1, 2, 7, 4, 11, 3]⟩,
  ⟨[49, 12, 82, 0], .iso 5 #[5, 10, 0, 8, 6, 9, 2, 1, 3, 11, 4, 7]⟩,
  ⟨[49, 66, 44, 0], .iso 5 #[5, 10, 0, 8, 6, 9, 1, 2, 7, 4, 11, 3]⟩,
  ⟨[50, 12, 81, 0], .iso 5 #[5, 8, 0, 10, 6, 9, 2, 1, 3, 11, 7, 4]⟩,
  ⟨[52, 66, 41, 0], .iso 5 #[5, 8, 0, 10, 6, 9, 1, 2, 4, 7, 11, 3]⟩]

theorem part5Checked :
    part5.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part6 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[56, 65, 38, 0], .iso 0 #[4, 8, 0, 10, 5, 9, 3, 1, 6, 7, 11, 2]⟩,
  ⟨[67, 34, 100, 0], .degree (some (.inr 3))⟩,
  ⟨[67, 96, 35, 0], .degree (some (.inr 2))⟩,
  ⟨[67, 96, 38, 0], .degree (some (.inr 3))⟩,
  ⟨[69, 24, 38, 0], .iso 7 #[3, 10, 0, 9, 4, 8, 7, 11, 1, 2, 5, 6]⟩,
  ⟨[70, 24, 37, 0], .iso 7 #[1, 8, 0, 11, 2, 9, 6, 10, 3, 4, 7, 5]⟩,
  ⟨[70, 24, 38, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 33, 88, 0], .iso 0 #[4, 10, 0, 8, 5, 9, 3, 1, 6, 7, 2, 11]⟩]

theorem part6Checked :
    part6.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part7 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[70, 34, 100, 0], .degree (some (.inr 3))⟩,
  ⟨[70, 36, 26, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 96, 35, 0], .degree (some (.inr 3))⟩,
  ⟨[70, 96, 38, 0], .degree (some (.inr 3))⟩,
  ⟨[73, 20, 42, 0], .iso 5 #[5, 10, 0, 8, 6, 9, 2, 1, 11, 3, 7, 4]⟩,
  ⟨[73, 34, 84, 0], .iso 5 #[5, 10, 0, 8, 6, 9, 1, 2, 4, 7, 3, 11]⟩,
  ⟨[74, 20, 41, 0], .iso 5 #[5, 8, 0, 10, 6, 9, 2, 1, 11, 3, 4, 7]⟩,
  ⟨[76, 34, 81, 0], .iso 5 #[5, 8, 0, 10, 6, 9, 1, 2, 7, 4, 3, 11]⟩]

theorem part7Checked :
    part7.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

end Erdos151.Order67.TwelveAtlasWidth56_6_7
