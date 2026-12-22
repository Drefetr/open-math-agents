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

def part8 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[81, 50, 12, 0], .iso 5 #[5, 10, 8, 0, 6, 9, 2, 1, 3, 11, 7, 4]⟩,
  ⟨[81, 76, 34, 0], .iso 5 #[5, 10, 8, 0, 6, 9, 1, 2, 7, 4, 3, 11]⟩,
  ⟨[82, 49, 12, 0], .iso 5 #[5, 8, 10, 0, 6, 9, 2, 1, 3, 11, 4, 7]⟩,
  ⟨[84, 73, 34, 0], .iso 5 #[5, 8, 10, 0, 6, 9, 1, 2, 4, 7, 3, 11]⟩,
  ⟨[88, 70, 33, 0], .iso 0 #[4, 8, 10, 0, 5, 9, 3, 1, 6, 7, 2, 11]⟩,
  ⟨[100, 14, 18, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 22, 10, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 26, 6, 0], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩]

theorem part8Checked :
    part8.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

def part9 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[100, 35, 66, 0], .degree (some (.inr 3))⟩,
  ⟨[100, 38, 66, 0], .degree (some (.inr 3))⟩,
  ⟨[100, 67, 34, 0], .degree (some (.inr 3))⟩,
  ⟨[100, 70, 34, 0], .degree (some (.inr 3))⟩,
  ⟨[104, 14, 17, 0], .iso 0 #[4, 8, 10, 0, 5, 9, 1, 3, 11, 2, 6, 7]⟩,
  ⟨[112, 22, 9, 0], .iso 0 #[4, 8, 10, 0, 5, 9, 1, 3, 2, 11, 6, 7]⟩]

theorem part9Checked :
    part9.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

end Erdos151.Order67.TwelveAtlasWidth56_6_8
