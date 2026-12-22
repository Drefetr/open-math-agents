import Order67ResidualTwelveExactAtlasData
import Order67TriangleFreeAtlasEightLevel7
import Order67TriangleFreeAtlasEightLevel4

/-! Checked exit and isomorphism witnesses for an exact width case. -/
namespace Erdos151.Order67.TwelveAtlasWidth56_6_4

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[6]?.getD #[]

def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[6, 26, 100, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[6, 100, 26, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[9, 22, 112, 0], .iso 0 #[4, 0, 10, 8, 5, 9, 1, 3, 2, 11, 6, 7]⟩,
  ⟨[9, 112, 22, 0], .iso 0 #[4, 0, 8, 10, 5, 9, 1, 3, 2, 11, 6, 7]⟩,
  ⟨[10, 22, 100, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[10, 100, 22, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[12, 21, 26, 0], .degree (some (.inr 5))⟩,
  ⟨[12, 22, 26, 0], .degree (some (.inr 5))⟩]

theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[12, 26, 21, 0], .degree (some (.inr 5))⟩,
  ⟨[12, 26, 22, 0], .degree (some (.inr 5))⟩,
  ⟨[12, 49, 82, 0], .iso 5 #[5, 0, 10, 8, 6, 9, 2, 1, 3, 11, 4, 7]⟩,
  ⟨[12, 50, 81, 0], .iso 5 #[5, 0, 8, 10, 6, 9, 2, 1, 3, 11, 7, 4]⟩,
  ⟨[12, 81, 50, 0], .iso 5 #[5, 0, 10, 8, 6, 9, 2, 1, 3, 11, 7, 4]⟩,
  ⟨[12, 82, 49, 0], .iso 5 #[5, 0, 8, 10, 6, 9, 2, 1, 3, 11, 4, 7]⟩,
  ⟨[17, 14, 104, 0], .iso 0 #[4, 0, 10, 8, 5, 9, 1, 3, 11, 2, 6, 7]⟩,
  ⟨[17, 104, 14, 0], .iso 0 #[4, 0, 8, 10, 5, 9, 1, 3, 11, 2, 6, 7]⟩]

theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part2 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[18, 14, 100, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[18, 100, 14, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[20, 13, 26, 0], .degree (some (.inr 5))⟩,
  ⟨[20, 14, 26, 0], .degree (some (.inr 5))⟩,
  ⟨[20, 26, 13, 0], .degree (some (.inr 5))⟩,
  ⟨[20, 26, 14, 0], .degree (some (.inr 5))⟩,
  ⟨[20, 41, 74, 0], .iso 5 #[5, 0, 10, 8, 6, 9, 2, 1, 11, 3, 4, 7]⟩,
  ⟨[20, 42, 73, 0], .iso 5 #[5, 0, 8, 10, 6, 9, 2, 1, 11, 3, 7, 4]⟩]

theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part3 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[20, 73, 42, 0], .iso 5 #[5, 0, 10, 8, 6, 9, 2, 1, 11, 3, 7, 4]⟩,
  ⟨[20, 74, 41, 0], .iso 5 #[5, 0, 8, 10, 6, 9, 2, 1, 11, 3, 4, 7]⟩,
  ⟨[24, 13, 21, 0], .degree (some (.inr 1))⟩,
  ⟨[24, 13, 22, 0], .degree (some (.inr 5))⟩,
  ⟨[24, 14, 21, 0], .degree (some (.inr 5))⟩,
  ⟨[24, 14, 22, 0], .degree (some (.inr 5))⟩,
  ⟨[24, 21, 13, 0], .degree (some (.inr 1))⟩,
  ⟨[24, 21, 14, 0], .degree (some (.inr 5))⟩]

theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

end Erdos151.Order67.TwelveAtlasWidth56_6_4
