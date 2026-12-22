import Order67ElevenAnchorCheapRecords
import Order67ElevenAnchorFourTwoCatalogue

/-! Four-vertex matching in the fixed complement-atlas labeling. -/

namespace Erdos151.Order67

def elevenFourTwoAtlasRows : Fin 4 → Nat := fun i => #[8,4,2,1][i.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_four_two_atlas_one_cheap :
    elevenCheapRecordCandidates elevenFourTwoAtlasRows ([1] ++ List.replicate 10 3) = [] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_four_two_atlas_two_cheap :
    elevenCheapRecordCandidates elevenFourTwoAtlasRows ([2,2] ++ List.replicate 9 3) = [] := by
  decide +kernel

theorem eleven_four_two_atlas_catalogue_empty (sizes : List Nat)
    (h : sizes ∈ elevenCatalogueSizeLists 4 2) :
    elevenCompleteRecordCandidates elevenFourTwoAtlasRows 2 sizes = [] := by
  rw [eleven_four_two_catalogue_sizes] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst sizes
    exact eleven_complete_records_empty_of_cheap_empty _ _ _ eleven_four_two_atlas_one_cheap
  · subst sizes
    exact eleven_complete_records_empty_of_cheap_empty _ _ _ eleven_four_two_atlas_two_cheap

end Erdos151.Order67
