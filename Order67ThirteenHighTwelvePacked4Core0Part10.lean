import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part10_rows_0 : List (Nat × Nat) := [(15883058578465,1), (15882823697440,1), (15875307504640,1), (15876415849505,2), (15878632539169,3), (15883065918497,4), (15876415882273,12), (15878563365921,2), (15882858333217,2), (15876415849504,2), (15878632571937,3), (15883065951265,4)]

private theorem packed_4_0_part10_check_0 :
    packed_4_0_part10_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part10_rows_1 : List (Nat × Nat) := [(15878632637473,12), (15882927604769,3), (15878632539168,3), (15883066016801,4), (15883066147873,12), (15883065918496,4), (15876415883297,5), (15878563366945,12), (15882858334241,12), (15876415882272,6), (15878630475809,2), (15882925443105,2)]

private theorem packed_4_0_part10_check_1 :
    packed_4_0_part10_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part10_rows_2 : List (Nat × Nat) := [(15878563365920,2), (15883059660833,2), (15882858333216,2), (15876415849472,2), (15878632572961,3), (15883065952289,4), (15878632638497,12), (15882927605793,3), (15878632571936,3), (15883066017825,4), (15883066148897,12), (15883065951264,4)]

private theorem packed_4_0_part10_check_2 :
    packed_4_0_part10_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part10_rows_3 : List (Nat × Nat) := [(15878632640545,5), (15882927607841,12), (15878632637472,6), (15883061825569,3), (15882927604768,3), (15878632539136,3), (15883066019873,4), (15883066150945,12), (15883066016800,4), (15883066155041,5), (15883066147872,6), (15883065918464,4)]

private theorem packed_4_0_part10_check_3 :
    packed_4_0_part10_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part10_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part10_rows_0,
  packed_4_0_part10_rows_1,
  packed_4_0_part10_rows_2,
  packed_4_0_part10_rows_3]

theorem packed_4_0_part10_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part10_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part10_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact packed_4_0_part10_check_0
    · exact packed_4_0_part10_check_1
    · exact packed_4_0_part10_check_2
    · exact packed_4_0_part10_check_3
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part10_checked
end Erdos151.Order67.RankTwelveSupport
