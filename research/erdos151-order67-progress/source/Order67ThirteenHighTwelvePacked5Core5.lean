import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_5_rows_0 : List (Nat × Nat) := [(563987155009,2), (567376152641,2), (567380346945,2), (563987220545,3), (567376218177,3), (563991414849,4), (567486318657,5), (567380543553,4), (567486449729,5), (567380414529,3), (567380545601,4), (567486451777,5)]

private theorem packed_5_5_check_0 :
    packed_5_5_rows_0.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_1 : List (Nat × Nat) := [(567380412482,2), (567380414530,3), (567380545602,4), (567486451778,5), (661697726529,2), (670287661121,2), (670291855425,2), (661697728577,3), (670287663169,3), (661701922881,4), (670560292929,5), (670291988545,4)]

private theorem packed_5_5_check_1 :
    packed_5_5_rows_1.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_2 : List (Nat × Nat) := [(670560424001,5), (670291857537,3), (670291988609,4), (670560424065,5), (670291857474,2), (670291857538,3), (670291988610,4), (670560424066,5), (567380413506,2), (567380414562,3), (567380545634,4), (567486451810,5)]

private theorem packed_5_5_check_2 :
    packed_5_5_rows_2.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_3 : List (Nat × Nat) := [(670291857506,2), (670291857539,3), (670291988611,4), (670560424067,5), (567380445250,2), (567380447298,3), (567380546626,4), (567486452802,5), (670291890242,2), (670291890306,3), (670291989634,4), (670560425090,5)]

private theorem packed_5_5_check_3 :
    packed_5_5_rows_3.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_4 : List (Nat × Nat) := [(567381461058,2), (567381463106,3), (567381594178,4), (567486484546,5), (670325411906,2), (670325411970,3), (670325543042,4), (670561472642,5), (567384541249,2), (567384606785,3), (567384737857,4), (567486580801,5)]

private theorem packed_5_5_check_4 :
    packed_5_5_rows_4.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_5 : List (Nat × Nat) := [(670426073153,2), (670426075201,3), (670426206273,4), (670564618305,5), (567385589825,2), (567385655361,3), (567385786433,4), (567486613569,5), (567385589826,2), (567385655362,50), (567385786434,66), (567486613570,82)]

private theorem packed_5_5_check_5 :
    packed_5_5_rows_5.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_6 : List (Nat × Nat) := [(567385589824,2), (567385657410,3), (567385788482,67), (567486615618,83), (567385655360,3), (567385792578,4), (567486619714,84), (567385786432,4), (567489770562,5), (567486613568,5), (601740150850,2), (601740152898,3)]

private theorem packed_5_5_check_6 :
    packed_5_5_rows_6.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_7 : List (Nat × Nat) := [(601740283970,4), (601846190146,5), (636099889217,2), (636099891265,3), (636100022337,4), (636205928513,5), (670459627585,2), (670459629633,3), (670459760705,4), (670565666881,5), (670459627586,2), (670459629634,50)]

private theorem packed_5_5_check_7 :
    packed_5_5_rows_7.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_8 : List (Nat × Nat) := [(670459760706,66), (670565666882,82), (670459627584,2), (670459629698,3), (670459760770,67), (670565666946,83), (670459629632,3), (670459764866,4), (670565671042,84), (670459760704,4), (670568980610,5), (670565666880,5)]

private theorem packed_5_5_check_8 :
    packed_5_5_rows_8.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_9 : List (Nat × Nat) := [(671365599298,2), (671365599362,3), (671365730434,4), (671634165890,5), (672439341121,2), (672439341185,3), (672439472257,4), (672707907713,5), (673513082945,2), (673513083009,3), (673513214081,4), (673781649537,5)]

private theorem packed_5_5_check_9 :
    packed_5_5_rows_9.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_10 : List (Nat × Nat) := [(673513082946,2), (673513083010,50), (673513214082,66), (673781649538,82), (673513082944,2), (673513083012,3), (673513214084,67), (673781649540,83), (673513083008,3), (673513218180,4), (673781653636,84), (673513214080,4)]

private theorem packed_5_5_check_10 :
    packed_5_5_rows_10.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

private def packed_5_5_rows_11 : List (Nat × Nat) := [(673790042244,5), (673781649536,5)]

private theorem packed_5_5_check_11 :
    packed_5_5_rows_11.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by decide +kernel

def packed_5_5_blocks : List (List (Nat × Nat)) := [
  packed_5_5_rows_0,
  packed_5_5_rows_1,
  packed_5_5_rows_2,
  packed_5_5_rows_3,
  packed_5_5_rows_4,
  packed_5_5_rows_5,
  packed_5_5_rows_6,
  packed_5_5_rows_7,
  packed_5_5_rows_8,
  packed_5_5_rows_9,
  packed_5_5_rows_10,
  packed_5_5_rows_11]

theorem packed_5_5_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_5_blocks.flatten) :
    packedCutCheck 5 13191552 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 13191552 z.1 z.2) = true := by
    simp only [packed_5_5_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_5_5_check_0
    · exact packed_5_5_check_1
    · exact packed_5_5_check_2
    · exact packed_5_5_check_3
    · exact packed_5_5_check_4
    · exact packed_5_5_check_5
    · exact packed_5_5_check_6
    · exact packed_5_5_check_7
    · exact packed_5_5_check_8
    · exact packed_5_5_check_9
    · exact packed_5_5_check_10
    · exact packed_5_5_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_5_checked
end Erdos151.Order67.RankTwelveSupport
