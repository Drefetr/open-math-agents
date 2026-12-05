import Order67ElevenAnchorFiveFourFourTwosM5B1
import Order67ElevenAnchorFiveFourFourTwosM5B2
import Order67ElevenAnchorFiveFourFourTwosM5B4
import Order67ElevenAnchorFiveFourFourTwosM5B6

/-! Cover the valid second masks for first mask 5. -/

namespace Erdos151.Order67

theorem eleven_five_four_four_twos_prefix5 :
    elevenPrefixRecordCandidates elevenFiveFourAtlasRows 2 5
      ([2,2,2] ++ List.replicate 7 3) = [] := by
  apply eleven_prefix_records_empty_of_second_prefixes
  intro n hn hOrder
  rw [eleven_five_four_size_two_choices] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h | h | h | h | h | h | h | h | h
  · subst n
    norm_num [elevenAnchorRecordKey] at hOrder
  · subst n
    norm_num [elevenAnchorRecordKey] at hOrder
  · subst n
    norm_num [elevenAnchorRecordKey] at hOrder
  · subst n
    norm_num [elevenAnchorRecordKey] at hOrder
  · subst n
    norm_num [elevenAnchorRecordKey] at hOrder
  · subst n
    have hc : 5 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 2 := by
      rw [eleven_five_four_size_two_choices]
      decide
    exact eleven_five_four_four_twos_m5_b1 ⟨5, by decide⟩ (by decide) hc hOrder
  · subst n
    have hc : 6 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 2 := by
      rw [eleven_five_four_size_two_choices]
      decide
    exact eleven_five_four_four_twos_m5_b1 ⟨6, by decide⟩ (by decide) hc hOrder
  · subst n
    have hc : 8 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 2 := by
      rw [eleven_five_four_size_two_choices]
      decide
    exact eleven_five_four_four_twos_m5_b2 ⟨8, by decide⟩ (by decide) hc hOrder
  · subst n
    have hc : 16 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 2 := by
      rw [eleven_five_four_size_two_choices]
      decide
    exact eleven_five_four_four_twos_m5_b4 ⟨16, by decide⟩ (by decide) hc hOrder
  · subst n
    have hc : 24 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 2 := by
      rw [eleven_five_four_size_two_choices]
      decide
    exact eleven_five_four_four_twos_m5_b6 ⟨24, by decide⟩ (by decide) hc hOrder

end Erdos151.Order67
