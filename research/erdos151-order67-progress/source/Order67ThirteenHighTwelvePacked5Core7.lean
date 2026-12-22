import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_7_rows_0 : List (Nat × Nat) := [(567486318657,5), (567486449729,5), (567486451777,5), (567486451778,5), (567487367201,5), (567487498273,5), (567487500321,5), (567487500353,5), (567486452802,5), (567487501377,5), (567486453825,5), (567487502369,5)]

private theorem packed_5_7_check_0 :
    packed_5_7_rows_0.all (fun z => packedCutCheck 5 13123618 z.1 z.2) = true := by decide +kernel

private def packed_5_7_rows_1 : List (Nat × Nat) := [(567486484546,5), (567487533121,5), (567486517313,5), (567487565857,5), (567486580801,5), (567487629345,5), (567385589793,1), (567486613569,5), (567385589826,2), (567486613570,5), (567385657410,3), (567486615618,5)]

private theorem packed_5_7_check_1 :
    packed_5_7_rows_1.all (fun z => packedCutCheck 5 13123618 z.1 z.2) = true := by decide +kernel

private def packed_5_7_rows_2 : List (Nat × Nat) := [(567385792578,4), (567486619714,5), (567489770562,8), (567486613568,5), (567419143201,1), (567487662113,5), (567419144257,2), (567487662145,5), (567419211841,3), (567487664193,5), (567419347009,4), (567487668289,5)]

private theorem packed_5_7_check_2 :
    packed_5_7_rows_2.all (fun z => packedCutCheck 5 13123618 z.1 z.2) = true := by decide +kernel

private def packed_5_7_rows_3 : List (Nat × Nat) := [(567489803329,8), (567487662112,5), (601846190146,5), (636205928513,5), (567420159009,1), (567487693857,5), (567420192801,2), (567487694881,5), (567420260385,3), (567487696929,5), (567420395553,4), (567487701025,5)]

private theorem packed_5_7_check_3 :
    packed_5_7_rows_3.all (fun z => packedCutCheck 5 13123618 z.1 z.2) = true := by decide +kernel

private def packed_5_7_rows_4 : List (Nat × Nat) := [(567489804321,8), (567487693856,5), (601847238721,5), (636206977057,5)]

private theorem packed_5_7_check_4 :
    packed_5_7_rows_4.all (fun z => packedCutCheck 5 13123618 z.1 z.2) = true := by decide +kernel

def packed_5_7_blocks : List (List (Nat × Nat)) := [
  packed_5_7_rows_0,
  packed_5_7_rows_1,
  packed_5_7_rows_2,
  packed_5_7_rows_3,
  packed_5_7_rows_4]

theorem packed_5_7_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_7_blocks.flatten) :
    packedCutCheck 5 13123618 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 13123618 z.1 z.2) = true := by
    simp only [packed_5_7_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact packed_5_7_check_0
    · exact packed_5_7_check_1
    · exact packed_5_7_check_2
    · exact packed_5_7_check_3
    · exact packed_5_7_check_4
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_7_checked
end Erdos151.Order67.RankTwelveSupport
