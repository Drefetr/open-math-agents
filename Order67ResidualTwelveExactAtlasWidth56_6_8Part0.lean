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

def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[11, 22, 96, 0], .iso 7 #[3, 10, 9, 0, 4, 8, 11, 7, 6, 5, 1, 2]⟩,
  ⟨[13, 21, 24, 0], .degree (some (.inr 1))⟩,
  ⟨[13, 22, 24, 0], .degree (some (.inr 5))⟩,
  ⟨[13, 26, 20, 0], .degree (some (.inr 5))⟩,
  ⟨[14, 19, 96, 0], .iso 7 #[1, 8, 11, 0, 2, 9, 10, 6, 5, 7, 3, 4]⟩,
  ⟨[14, 21, 24, 0], .degree (some (.inr 5))⟩,
  ⟨[14, 22, 24, 0], .degree (some (.inr 5))⟩,
  ⟨[14, 22, 96, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩]

theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[14, 26, 20, 0], .degree (some (.inr 5))⟩,
  ⟨[14, 100, 18, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[14, 104, 17, 0], .iso 0 #[4, 10, 8, 0, 5, 9, 1, 3, 11, 2, 6, 7]⟩,
  ⟨[19, 14, 96, 0], .iso 7 #[3, 10, 9, 0, 4, 8, 11, 7, 5, 6, 1, 2]⟩,
  ⟨[21, 13, 24, 0], .degree (some (.inr 1))⟩,
  ⟨[21, 14, 24, 0], .degree (some (.inr 5))⟩,
  ⟨[21, 26, 12, 0], .degree (some (.inr 5))⟩,
  ⟨[22, 11, 96, 0], .iso 7 #[1, 8, 11, 0, 2, 9, 10, 6, 7, 5, 3, 4]⟩]

theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part2 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[22, 13, 24, 0], .degree (some (.inr 5))⟩,
  ⟨[22, 14, 24, 0], .degree (some (.inr 5))⟩,
  ⟨[22, 14, 96, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[22, 26, 12, 0], .degree (some (.inr 5))⟩,
  ⟨[22, 100, 10, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[22, 112, 9, 0], .iso 0 #[4, 10, 8, 0, 5, 9, 1, 3, 2, 11, 6, 7]⟩,
  ⟨[26, 13, 20, 0], .degree (some (.inr 5))⟩,
  ⟨[26, 14, 20, 0], .degree (some (.inr 5))⟩]

theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part3 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[26, 21, 12, 0], .degree (some (.inr 5))⟩,
  ⟨[26, 22, 12, 0], .degree (some (.inr 5))⟩,
  ⟨[26, 38, 68, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 70, 36, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 100, 6, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[35, 67, 96, 0], .degree (some (.inr 2))⟩,
  ⟨[35, 70, 96, 0], .degree (some (.inr 3))⟩,
  ⟨[35, 100, 66, 0], .degree (some (.inr 3))⟩]

theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

end Erdos151.Order67.TwelveAtlasWidth56_6_8
