import Order67ElevenAnchorFiveFourCatalogue
import Order67ElevenAnchorFiveFourZeroTwo
import Order67ElevenAnchorFiveFourOneOneFinal
import Order67ElevenAnchorFiveFourOneTwo
import Order67ElevenAnchorFiveFourOneTwoTwoFinal
import Order67ElevenAnchorFiveFourTwoTwoTwo
import Order67ElevenAnchorFiveFourFourTwosChecked

/-! Exhaust the catalogue profiles for the five-vertex four-edge atlas shape. -/

namespace Erdos151.Order67

theorem eleven_five_four_catalogue_empty (sizes : List Nat)
    (h : sizes ∈ elevenCatalogueSizeLists 5 4) :
    elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4 sizes = [] := by
  rw [eleven_five_four_catalogue_sizes] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst sizes
    exact eleven_five_four_zero_two_empty
  · subst sizes
    exact eleven_five_four_one_one_prefix_empty
  · subst sizes
    exact eleven_five_four_one_two_two_empty
  · subst sizes
    exact eleven_five_four_one_two_empty
  · subst sizes
    exact eleven_five_four_four_twos_empty_checked
  · subst sizes
    exact eleven_five_four_two_two_two_empty

end Erdos151.Order67
