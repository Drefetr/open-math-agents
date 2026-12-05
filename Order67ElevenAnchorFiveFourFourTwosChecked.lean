import Order67ElevenAnchorFiveFourFourTwosPrefix0
import Order67ElevenAnchorFiveFourFourTwosPrefix1
import Order67ElevenAnchorFiveFourFourTwosPrefix2
import Order67ElevenAnchorFiveFourFourTwosPrefix3
import Order67ElevenAnchorFiveFourFourTwosPrefix4
import Order67ElevenAnchorFiveFourFourTwosPrefix5
import Order67ElevenAnchorFiveFourFourTwosPrefix6
import Order67ElevenAnchorFiveFourFourTwosPrefix8
import Order67ElevenAnchorFiveFourFourTwosPrefix16
import Order67ElevenAnchorFiveFourFourTwosPrefix24

/-! Cover every valid first and second mask in this profile. -/

namespace Erdos151.Order67

theorem eleven_five_four_four_twos_empty_checked :
    elevenCompleteRecordCandidates elevenFiveFourAtlasRows 4 ([2,2,2,2] ++ List.replicate 7 3) = [] := by
  apply eleven_complete_records_empty_of_prefixes
  intro m hm
  rw [eleven_five_four_size_two_choices] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h
  · subst m
    exact eleven_five_four_four_twos_prefix0
  · subst m
    exact eleven_five_four_four_twos_prefix1
  · subst m
    exact eleven_five_four_four_twos_prefix2
  · subst m
    exact eleven_five_four_four_twos_prefix3
  · subst m
    exact eleven_five_four_four_twos_prefix4
  · subst m
    exact eleven_five_four_four_twos_prefix5
  · subst m
    exact eleven_five_four_four_twos_prefix6
  · subst m
    exact eleven_five_four_four_twos_prefix8
  · subst m
    exact eleven_five_four_four_twos_prefix16
  · subst m
    exact eleven_five_four_four_twos_prefix24

end Erdos151.Order67
