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

def part4 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[24, 22, 13, 0], .degree (some (.inr 5))⟩,
  ⟨[24, 22, 14, 0], .degree (some (.inr 5))⟩,
  ⟨[24, 37, 70, 0], .iso 7 #[3, 0, 10, 9, 4, 8, 7, 11, 1, 2, 6, 5]⟩,
  ⟨[24, 38, 69, 0], .iso 7 #[1, 0, 8, 11, 2, 9, 6, 10, 3, 4, 5, 7]⟩,
  ⟨[24, 38, 70, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[24, 69, 38, 0], .iso 7 #[3, 0, 10, 9, 4, 8, 7, 11, 1, 2, 5, 6]⟩,
  ⟨[24, 70, 37, 0], .iso 7 #[1, 0, 8, 11, 2, 9, 6, 10, 3, 4, 7, 5]⟩,
  ⟨[24, 70, 38, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩]

theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part5 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[33, 70, 88, 0], .iso 0 #[4, 0, 10, 8, 5, 9, 3, 1, 6, 7, 2, 11]⟩,
  ⟨[33, 88, 70, 0], .iso 0 #[4, 0, 8, 10, 5, 9, 3, 1, 6, 7, 2, 11]⟩,
  ⟨[34, 67, 100, 0], .degree (some (.inr 3))⟩,
  ⟨[34, 70, 100, 0], .degree (some (.inr 3))⟩,
  ⟨[34, 73, 84, 0], .iso 5 #[5, 0, 10, 8, 6, 9, 1, 2, 4, 7, 3, 11]⟩,
  ⟨[34, 76, 81, 0], .iso 5 #[5, 0, 8, 10, 6, 9, 1, 2, 7, 4, 3, 11]⟩,
  ⟨[34, 81, 76, 0], .iso 5 #[5, 0, 10, 8, 6, 9, 1, 2, 7, 4, 3, 11]⟩,
  ⟨[34, 84, 73, 0], .iso 5 #[5, 0, 8, 10, 6, 9, 1, 2, 4, 7, 3, 11]⟩]

theorem part5Checked :
    part5.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part6 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[34, 100, 67, 0], .degree (some (.inr 3))⟩,
  ⟨[34, 100, 70, 0], .degree (some (.inr 3))⟩,
  ⟨[36, 26, 70, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[36, 70, 26, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[65, 38, 56, 0], .iso 0 #[4, 0, 10, 8, 5, 9, 3, 1, 6, 7, 11, 2]⟩,
  ⟨[65, 56, 38, 0], .iso 0 #[4, 0, 8, 10, 5, 9, 3, 1, 6, 7, 11, 2]⟩,
  ⟨[66, 35, 100, 0], .degree (some (.inr 3))⟩,
  ⟨[66, 38, 100, 0], .degree (some (.inr 3))⟩]

theorem part6Checked :
    part6.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part7 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[66, 41, 52, 0], .iso 5 #[5, 0, 10, 8, 6, 9, 1, 2, 4, 7, 11, 3]⟩,
  ⟨[66, 44, 49, 0], .iso 5 #[5, 0, 8, 10, 6, 9, 1, 2, 7, 4, 11, 3]⟩,
  ⟨[66, 49, 44, 0], .iso 5 #[5, 0, 10, 8, 6, 9, 1, 2, 7, 4, 11, 3]⟩,
  ⟨[66, 52, 41, 0], .iso 5 #[5, 0, 8, 10, 6, 9, 1, 2, 4, 7, 11, 3]⟩,
  ⟨[66, 100, 35, 0], .degree (some (.inr 3))⟩,
  ⟨[66, 100, 38, 0], .degree (some (.inr 3))⟩,
  ⟨[68, 26, 38, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[68, 38, 26, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩]

theorem part7Checked :
    part7.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

end Erdos151.Order67.TwelveAtlasWidth56_6_4
