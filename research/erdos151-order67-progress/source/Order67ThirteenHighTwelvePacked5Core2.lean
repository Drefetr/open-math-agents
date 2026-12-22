import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_2_rows_0 : List (Nat × Nat) := [(567481176129,5), (567481211969,5), (567481212033,5), (567481212034,5), (567484223553,5), (567484354625,5), (567484354689,5), (567484354690,5), (567486318657,5), (567486449729,5), (567486451777,5), (567486451778,5)]

private theorem packed_5_2_check_0 :
    packed_5_2_rows_0.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_1 : List (Nat × Nat) := [(567487367201,5), (567487498273,5), (567487500321,5), (567487500353,5), (567488548929,5), (670560292929,5), (670560424001,5), (670560424065,5), (670560424066,5), (567481212035,5), (567484354691,5), (567486451810,5)]

private theorem packed_5_2_check_1 :
    packed_5_2_rows_1.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_2 : List (Nat × Nat) := [(567487500385,5), (670560424067,5), (567481212066,5), (567484355714,5), (567486452802,5), (567487501377,5), (670560425090,5), (567481212097,5), (567484356737,5), (567486453825,5), (567487502369,5), (670560426113,5)]

private theorem packed_5_2_check_2 :
    packed_5_2_rows_2.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_3 : List (Nat × Nat) := [(567481212129,5), (567481212130,5), (567212743812,3), (567481212132,5), (567212777703,4), (567481213159,5), (567489601767,5), (567481212128,5), (567482260610,5), (567483309185,5), (567484357761,5), (567484357762,5)]

private theorem packed_5_2_check_3 :
    packed_5_2_rows_3.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_4 : List (Nat × Nat) := [(567313404036,3), (567484357764,5), (567313440996,4), (567484358884,5), (567489700068,5), (567484357760,5), (567485406273,5), (567486454849,5), (567486454850,5), (567380512898,3), (567486454914,5), (567380549858,4)]

private theorem packed_5_2_check_4 :
    packed_5_2_rows_4.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_5 : List (Nat × Nat) := [(567486456034,5), (567489765602,5), (567486454848,5), (567487503393,5), (567487503425,5), (567414067329,3), (567487503489,5), (567414104289,4), (567487504609,5), (567489798369,5), (567487503392,5), (601840950402,5)]

private theorem packed_5_2_check_5 :
    packed_5_2_rows_5.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_6 : List (Nat × Nat) := [(636200688769,5), (670560427137,5), (670560427138,5), (670291955844,3), (670560427140,5), (670291992804,4), (670560428260,5), (670568816868,6), (670560427136,5), (567484387458,5), (567486484546,5), (567487533121,5)]

private theorem packed_5_2_check_6 :
    packed_5_2_rows_6.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_7 : List (Nat × Nat) := [(670561472642,5), (567484420225,5), (567486517313,5), (567487565857,5), (670562521217,5), (567484452993,5), (567484452994,5), (567316451460,3), (567484452996,5), (567316586628,4), (567484457092,5), (567489703044,5)]

private theorem packed_5_2_check_7 :
    packed_5_2_rows_7.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_8 : List (Nat × Nat) := [(567484452992,5), (567485501505,5), (567486550081,5), (567486550082,5), (567383560322,3), (567486550146,5), (567383695490,4), (567486554242,5), (567489768578,5), (567486550080,5), (567487598625,5), (567487598657,5)]

private theorem packed_5_2_check_8 :
    packed_5_2_rows_8.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_9 : List (Nat × Nat) := [(567417114753,3), (567487598721,5), (567417249921,4), (567487602817,5), (567489801345,5), (567487598624,5), (601844093058,5), (636203831425,5), (670563569793,5), (670563569794,5), (670392520836,3), (670563569796,5)]

private theorem packed_5_2_check_9 :
    packed_5_2_rows_9.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_10 : List (Nat × Nat) := [(670392656004,4), (670563573892,5), (670568915076,8), (670563569792,5), (567486580801,5), (567487629345,5), (670564618305,5), (567486613569,5), (567486613570,5), (567385657410,3), (567486615618,5), (567385792578,4)]

private theorem packed_5_2_check_10 :
    packed_5_2_rows_10.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_11 : List (Nat × Nat) := [(567486619714,5), (567489770562,8), (567486613568,5), (567487662113,5), (567487662145,5), (567419211841,3), (567487664193,5), (567419347009,4), (567487668289,5), (567489803329,8), (567487662112,5), (601846190146,5)]

private theorem packed_5_2_check_11 :
    packed_5_2_rows_11.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_12 : List (Nat × Nat) := [(636205928513,5), (670565666881,5), (670565666882,5), (670459629698,3), (670565666946,5), (670459764866,4), (670565671042,5), (670568980610,7), (670565666880,5), (567487693857,5), (567487694881,5), (567420260385,3)]

private theorem packed_5_2_check_12 :
    packed_5_2_rows_12.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_13 : List (Nat × Nat) := [(567487696929,5), (567420395553,4), (567487701025,5), (567489804321,8), (567487693856,5), (601847238721,5), (636206977057,5), (670566715425,5), (670566715457,5), (670493184129,3), (670566715521,5), (670493319297,4)]

private theorem packed_5_2_check_13 :
    packed_5_2_rows_13.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_14 : List (Nat × Nat) := [(670566719617,5), (670569013377,7), (670566715424,5), (671634165890,5), (672707907713,5), (673781649537,5), (673781649538,5), (673513083012,3), (673781649540,5), (673513218180,4), (673781653636,5), (673790042244,10)]

private theorem packed_5_2_check_14 :
    packed_5_2_rows_14.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

private def packed_5_2_rows_15 : List (Nat × Nat) := [(673781649536,5)]

private theorem packed_5_2_check_15 :
    packed_5_2_rows_15.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by decide +kernel

def packed_5_2_blocks : List (List (Nat × Nat)) := [
  packed_5_2_rows_0,
  packed_5_2_rows_1,
  packed_5_2_rows_2,
  packed_5_2_rows_3,
  packed_5_2_rows_4,
  packed_5_2_rows_5,
  packed_5_2_rows_6,
  packed_5_2_rows_7,
  packed_5_2_rows_8,
  packed_5_2_rows_9,
  packed_5_2_rows_10,
  packed_5_2_rows_11,
  packed_5_2_rows_12,
  packed_5_2_rows_13,
  packed_5_2_rows_14,
  packed_5_2_rows_15]

theorem packed_5_2_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_2_blocks.flatten) :
    packedCutCheck 5 13123584 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 13123584 z.1 z.2) = true := by
    simp only [packed_5_2_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_5_2_check_0
    · exact packed_5_2_check_1
    · exact packed_5_2_check_2
    · exact packed_5_2_check_3
    · exact packed_5_2_check_4
    · exact packed_5_2_check_5
    · exact packed_5_2_check_6
    · exact packed_5_2_check_7
    · exact packed_5_2_check_8
    · exact packed_5_2_check_9
    · exact packed_5_2_check_10
    · exact packed_5_2_check_11
    · exact packed_5_2_check_12
    · exact packed_5_2_check_13
    · exact packed_5_2_check_14
    · exact packed_5_2_check_15
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_2_checked
end Erdos151.Order67.RankTwelveSupport
