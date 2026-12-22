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

def part8 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[81, 12, 50, 0], .iso 5 #[5, 10, 0, 8, 6, 9, 2, 1, 3, 11, 7, 4]⟩,
  ⟨[81, 34, 76, 0], .iso 5 #[5, 10, 0, 8, 6, 9, 1, 2, 7, 4, 3, 11]⟩,
  ⟨[82, 12, 49, 0], .iso 5 #[5, 8, 0, 10, 6, 9, 2, 1, 3, 11, 4, 7]⟩,
  ⟨[84, 34, 73, 0], .iso 5 #[5, 8, 0, 10, 6, 9, 1, 2, 4, 7, 3, 11]⟩,
  ⟨[88, 33, 70, 0], .iso 0 #[4, 8, 0, 10, 5, 9, 3, 1, 6, 7, 2, 11]⟩,
  ⟨[100, 6, 26, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 10, 22, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 18, 14, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩]

theorem part8Checked :
    part8.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part9 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[100, 34, 67, 0], .degree (some (.inr 3))⟩,
  ⟨[100, 34, 70, 0], .degree (some (.inr 3))⟩,
  ⟨[100, 66, 35, 0], .degree (some (.inr 3))⟩,
  ⟨[100, 66, 38, 0], .degree (some (.inr 3))⟩,
  ⟨[104, 17, 14, 0], .iso 0 #[4, 8, 0, 10, 5, 9, 1, 3, 11, 2, 6, 7]⟩,
  ⟨[112, 9, 22, 0], .iso 0 #[4, 8, 0, 10, 5, 9, 1, 3, 2, 11, 6, 7]⟩]

theorem part9Checked :
    part9.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

end Erdos151.Order67.TwelveAtlasWidth56_6_7
