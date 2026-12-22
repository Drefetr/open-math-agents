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

def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[11, 96, 22, 0], .iso 7 #[3, 10, 0, 9, 4, 8, 11, 7, 6, 5, 1, 2]⟩,
  ⟨[13, 20, 26, 0], .degree (some (.inr 5))⟩,
  ⟨[13, 24, 21, 0], .degree (some (.inr 1))⟩,
  ⟨[13, 24, 22, 0], .degree (some (.inr 5))⟩,
  ⟨[14, 17, 104, 0], .iso 0 #[4, 10, 0, 8, 5, 9, 1, 3, 11, 2, 6, 7]⟩,
  ⟨[14, 18, 100, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[14, 20, 26, 0], .degree (some (.inr 5))⟩,
  ⟨[14, 24, 21, 0], .degree (some (.inr 5))⟩]

theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[14, 24, 22, 0], .degree (some (.inr 5))⟩,
  ⟨[14, 96, 19, 0], .iso 7 #[1, 8, 0, 11, 2, 9, 10, 6, 5, 7, 3, 4]⟩,
  ⟨[14, 96, 22, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[19, 96, 14, 0], .iso 7 #[3, 10, 0, 9, 4, 8, 11, 7, 5, 6, 1, 2]⟩,
  ⟨[21, 12, 26, 0], .degree (some (.inr 5))⟩,
  ⟨[21, 24, 13, 0], .degree (some (.inr 1))⟩,
  ⟨[21, 24, 14, 0], .degree (some (.inr 5))⟩,
  ⟨[22, 9, 112, 0], .iso 0 #[4, 10, 0, 8, 5, 9, 1, 3, 2, 11, 6, 7]⟩]

theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part2 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[22, 10, 100, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[22, 12, 26, 0], .degree (some (.inr 5))⟩,
  ⟨[22, 24, 13, 0], .degree (some (.inr 5))⟩,
  ⟨[22, 24, 14, 0], .degree (some (.inr 5))⟩,
  ⟨[22, 96, 11, 0], .iso 7 #[1, 8, 0, 11, 2, 9, 10, 6, 7, 5, 3, 4]⟩,
  ⟨[22, 96, 14, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 6, 100, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 12, 21, 0], .degree (some (.inr 5))⟩]

theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part3 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[26, 12, 22, 0], .degree (some (.inr 5))⟩,
  ⟨[26, 20, 13, 0], .degree (some (.inr 5))⟩,
  ⟨[26, 20, 14, 0], .degree (some (.inr 5))⟩,
  ⟨[26, 36, 70, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 68, 38, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[35, 66, 100, 0], .degree (some (.inr 3))⟩,
  ⟨[35, 96, 67, 0], .degree (some (.inr 2))⟩,
  ⟨[35, 96, 70, 0], .degree (some (.inr 3))⟩]

theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

end Erdos151.Order67.TwelveAtlasWidth56_6_7
