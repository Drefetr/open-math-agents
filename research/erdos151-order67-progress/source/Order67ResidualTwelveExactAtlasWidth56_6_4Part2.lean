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

def part8 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[96, 11, 22, 0], .iso 7 #[3, 0, 10, 9, 4, 8, 11, 7, 6, 5, 1, 2]⟩,
  ⟨[96, 14, 19, 0], .iso 7 #[1, 0, 8, 11, 2, 9, 10, 6, 5, 7, 3, 4]⟩,
  ⟨[96, 14, 22, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[96, 19, 14, 0], .iso 7 #[3, 0, 10, 9, 4, 8, 11, 7, 5, 6, 1, 2]⟩,
  ⟨[96, 22, 11, 0], .iso 7 #[1, 0, 8, 11, 2, 9, 10, 6, 7, 5, 3, 4]⟩,
  ⟨[96, 22, 14, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[96, 35, 67, 0], .degree (some (.inr 2))⟩,
  ⟨[96, 35, 70, 0], .degree (some (.inr 3))⟩]

theorem part8Checked :
    part8.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part9 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[96, 38, 67, 0], .degree (some (.inr 3))⟩,
  ⟨[96, 38, 70, 0], .degree (some (.inr 3))⟩,
  ⟨[96, 67, 35, 0], .degree (some (.inr 2))⟩,
  ⟨[96, 67, 38, 0], .degree (some (.inr 3))⟩,
  ⟨[96, 70, 35, 0], .degree (some (.inr 3))⟩,
  ⟨[96, 70, 38, 0], .degree (some (.inr 3))⟩]

theorem part9Checked :
    part9.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

end Erdos151.Order67.TwelveAtlasWidth56_6_4
