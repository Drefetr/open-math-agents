import Order67ElevenAnchorFiveFourFourTwosM3N4
import Order67ElevenAnchorFiveFourFourTwosM3N5
import Order67ElevenAnchorFiveFourFourTwosM3N6

/-! Cover the valid second masks in this range. -/

namespace Erdos151.Order67

theorem eleven_five_four_four_twos_m3_b1 : ∀ n : Fin 32, n.val / 4 = 1 →
    n.val ∈ elevenAnchorChoices elevenFiveFourAtlasRows 2 →
    elevenAnchorRecordKey 5 (2,3) ≤ elevenAnchorRecordKey 5 (2,n.val) →
    elevenTwoPrefixRecordCandidates elevenFiveFourAtlasRows 2 3 2 n.val
      ([2,2] ++ List.replicate 7 3) = [] := by
  intro n hb hn hOrder
  rw [eleven_five_four_size_two_choices] at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  have hc : n.val = 4 ∨ n.val = 5 ∨ n.val = 6 := by omega
  rcases hc with h | h | h
  · simpa [h] using eleven_five_four_four_twos_m3_n4
  · simpa [h] using eleven_five_four_four_twos_m3_n5
  · simpa [h] using eleven_five_four_four_twos_m3_n6

end Erdos151.Order67
