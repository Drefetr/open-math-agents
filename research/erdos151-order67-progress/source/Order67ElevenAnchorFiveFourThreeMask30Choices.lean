import Order67ElevenAnchorFiveFourChoices
import Order67ElevenAnchorFiveFourThreeMask30Choice0
import Order67ElevenAnchorFiveFourThreeMask30Choice1
import Order67ElevenAnchorFiveFourThreeMask30Choice2
import Order67ElevenAnchorFiveFourThreeMask30Choice3
import Order67ElevenAnchorFiveFourThreeMask30Choice4
import Order67ElevenAnchorFiveFourThreeMask30Choice5
import Order67ElevenAnchorFiveFourThreeMask30Choice6
import Order67ElevenAnchorFiveFourThreeMask30Choice8
import Order67ElevenAnchorFiveFourThreeMask30Choice16
import Order67ElevenAnchorFiveFourThreeMask30Choice24

/-! Combine the checked ordered mask pairs. -/

namespace Erdos151.Order67

theorem eleven_five_four_three_mask30 :
    30 ∈ elevenAnchorChoices elevenFiveFourAtlasRows 1 →
    (elevenPrefixRecordCandidates elevenFiveFourAtlasRows 1 30
      ([2,2] ++ List.replicate 8 3)).all (fun r => decide (r ∈ elevenFiveFourThreeRecords)) = true := by
  intro hm
  apply List.all_eq_true.mpr
  intro r hr
  apply decide_eq_true
  apply eleven_prefix_record_mem_of_second_cover elevenFiveFourAtlasRows 1 30 2
    ([2] ++ List.replicate 8 3) elevenFiveFourThreeRecords
  · intro n hn hOrder t ht
    rw [eleven_five_four_size_two_choices] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h | h | h | h | h | h | h | h
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice0) t ht)
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice1) t ht)
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice2) t ht)
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice3) t ht)
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice4) t ht)
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice5) t ht)
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice6) t ht)
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice8) t ht)
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice16) t ht)
    · subst n
      exact of_decide_eq_true ((List.all_eq_true.mp eleven_five_four_three_mask30_choice24) t ht)
  · exact hr

end Erdos151.Order67
