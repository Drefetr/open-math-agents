import Order67ElevenAnchorCheapRecords
import Order67ElevenAnchorFourThreeCatalogue

/-! Cheap finite checks for the triangle-plus-isolate residue. -/

namespace Erdos151.Order67

def elevenFourThreeTriangleRows : Fin 4 → Nat := fun i => #[6,5,3,0][i.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_four_three_triangle_one_cheap :
    elevenCheapRecordCandidates elevenFourThreeTriangleRows ([1] ++ List.replicate 10 3) = [] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_four_three_triangle_two_cheap :
    elevenCheapRecordCandidates elevenFourThreeTriangleRows ([2,2] ++ List.replicate 9 3) = [] := by
  decide +kernel

theorem eleven_four_three_triangle_catalogue_empty (sizes : List Nat)
    (h : sizes ∈ elevenCatalogueSizeLists 4 3) :
    elevenCompleteRecordCandidates elevenFourThreeTriangleRows 3 sizes = [] := by
  rw [eleven_four_three_catalogue_sizes] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst sizes
    exact eleven_complete_records_empty_of_cheap_empty _ _ _ eleven_four_three_triangle_one_cheap
  · subst sizes
    exact eleven_complete_records_empty_of_cheap_empty _ _ _ eleven_four_three_triangle_two_cheap

end Erdos151.Order67
