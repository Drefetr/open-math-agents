import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_4_rows_0 : List (Nat × Nat) := [(558622806081,4), (567481176129,5), (567212776513,4), (567481211969,5), (567212776577,4), (567481212033,5), (567212776578,4), (567481212034,5), (563991414849,4), (567486318657,5), (567380543553,4), (567486449729,5)]

private theorem packed_5_4_check_0 :
    packed_5_4_rows_0.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_1 : List (Nat × Nat) := [(567380545601,4), (567486451777,5), (567380545602,4), (567486451778,5), (661701922881,4), (670560292929,5), (670291988545,4), (670560424001,5), (670291988609,4), (670560424065,5), (670291988610,4), (670560424066,5)]

private theorem packed_5_4_check_1 :
    packed_5_4_rows_1.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_2 : List (Nat × Nat) := [(567212776579,4), (567481212035,5), (567380545634,4), (567486451810,5), (670291988611,4), (670560424067,5), (567212776610,4), (567481212066,5), (567380546626,4), (567486452802,5), (670291989634,4), (670560425090,5)]

private theorem packed_5_4_check_2 :
    packed_5_4_rows_2.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_3 : List (Nat × Nat) := [(567212776641,4), (567481212097,5), (567380547649,4), (567486453825,5), (670291990657,4), (670560426113,5), (567212776673,4), (567481212129,5), (567212743746,2), (567212776674,4), (567481212130,5), (567212743812,3)]

private theorem packed_5_4_check_3 :
    packed_5_4_rows_3.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_4 : List (Nat × Nat) := [(567212776676,4), (567481212132,5), (567212777703,4), (567481213159,84), (567212776672,4), (567489601767,5), (567481212128,5), (567246331010,4), (567482260610,5), (567346994241,4), (567485406273,5), (567380548673,4)]

private theorem packed_5_4_check_4 :
    packed_5_4_rows_4.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_5 : List (Nat × Nat) := [(567486454849,5), (567380510786,2), (567380548674,4), (567486454850,5), (567380512898,3), (567380548738,4), (567486454914,5), (567380549858,6), (567486456034,84), (567380548672,4), (567489765602,5), (567486454848,5)]

private theorem packed_5_4_check_5 :
    packed_5_4_rows_5.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_6 : List (Nat × Nat) := [(601572514946,4), (601840950402,5), (635932253313,4), (636200688769,5), (670291991681,4), (670560427137,5), (670291955778,2), (670291991682,4), (670560427138,5), (670291955844,3), (670291991684,4), (670560427140,5)]

private theorem packed_5_4_check_6 :
    packed_5_4_rows_6.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_7 : List (Nat × Nat) := [(670291992804,4), (670560428260,84), (670291991680,4), (670568816868,6), (670560427136,5), (567381594178,4), (567486484546,5), (670325543042,4), (670561472642,5), (567384737857,4), (567486580801,5), (670426206273,4)]

private theorem packed_5_4_check_7 :
    packed_5_4_rows_7.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_8 : List (Nat × Nat) := [(670564618305,5), (567385786433,4), (567486613569,5), (567385589826,2), (567385786434,4), (567486613570,5), (567385657410,3), (567385788482,4), (567486615618,5), (567385792578,10), (567486619714,84), (567385786432,4)]

private theorem packed_5_4_check_8 :
    packed_5_4_rows_8.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_9 : List (Nat × Nat) := [(567489770562,5), (567486613568,5), (601740283970,4), (601846190146,5), (636100022337,4), (636205928513,5), (670459760705,4), (670565666881,5), (670459627586,2), (670459760706,4), (670565666882,5), (670459629698,3)]

private theorem packed_5_4_check_9 :
    packed_5_4_rows_9.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_10 : List (Nat × Nat) := [(670459760770,4), (670565666946,5), (670459764866,11), (670565671042,84), (670459760704,4), (670568980610,8), (670565666880,5), (671365730434,4), (671634165890,5), (672439472257,4), (672707907713,5), (673513214081,4)]

private theorem packed_5_4_check_10 :
    packed_5_4_rows_10.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

private def packed_5_4_rows_11 : List (Nat × Nat) := [(673781649537,5), (673513082946,2), (673513214082,4), (673781649538,5), (673513083012,3), (673513214084,4), (673781649540,5), (673513218180,4), (673781653636,84), (673513214080,4), (673790042244,8), (673781649536,5)]

private theorem packed_5_4_check_11 :
    packed_5_4_rows_11.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by decide +kernel

def packed_5_4_blocks : List (List (Nat × Nat)) := [
  packed_5_4_rows_0,
  packed_5_4_rows_1,
  packed_5_4_rows_2,
  packed_5_4_rows_3,
  packed_5_4_rows_4,
  packed_5_4_rows_5,
  packed_5_4_rows_6,
  packed_5_4_rows_7,
  packed_5_4_rows_8,
  packed_5_4_rows_9,
  packed_5_4_rows_10,
  packed_5_4_rows_11]

theorem packed_5_4_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_4_blocks.flatten) :
    packedCutCheck 5 13189376 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 13189376 z.1 z.2) = true := by
    simp only [packed_5_4_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_5_4_check_0
    · exact packed_5_4_check_1
    · exact packed_5_4_check_2
    · exact packed_5_4_check_3
    · exact packed_5_4_check_4
    · exact packed_5_4_check_5
    · exact packed_5_4_check_6
    · exact packed_5_4_check_7
    · exact packed_5_4_check_8
    · exact packed_5_4_check_9
    · exact packed_5_4_check_10
    · exact packed_5_4_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_4_checked
end Erdos151.Order67.RankTwelveSupport
