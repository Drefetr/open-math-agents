import Order67ElevenAnchorResidualAtlas

/-! Edge-count filters for the small complement-atlas shapes. -/

namespace Erdos151.Order67

def elevenResidueAtlasGood4 : List Nat := [4, 5, 6]
def elevenResidueAtlasGood5 : List Nat := [4, 5, 7, 8, 9, 10, 11, 13]
def elevenResidueAtlasGood6 : List Nat := [9, 16, 18, 19, 20, 21, 23, 24, 25, 28, 31, 32, 33]

set_option maxHeartbeats 0 in
theorem eleven_residue_atlas_filter4 : ∀ i : Fin 7,
    i.val ∈ residualAtlasGood4 →
    ((atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card ≤ 3 →
    i.val ∈ elevenResidueAtlasGood4 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem eleven_residue_atlas_filter5 : ∀ i : Fin 14,
    i.val ∈ residualAtlasGood5 →
    ((atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card ≤ 7 →
    i.val ∈ elevenResidueAtlasGood5 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem eleven_residue_atlas_filter6 : ∀ i : Fin 38,
    i.val ∈ residualAtlasGood6 →
    ((atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[]))ᶜ).edgeFinset.card ≤ 10 →
    i.val ∈ elevenResidueAtlasGood6 := by
  decide +kernel

end Erdos151.Order67
