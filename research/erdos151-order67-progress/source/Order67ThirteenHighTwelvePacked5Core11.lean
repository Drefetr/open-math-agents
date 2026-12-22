import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_11_rows_0 : List (Nat × Nat) := [(567074162721,5), (567208380449,5), (567212574753,5), (567208445985,5), (567212640289,5), (567212642337,5), (567208446017,5), (567212640321,5), (567212642369,5), (567212642370,5), (567208447041,5), (567212641345,5)]

private theorem packed_5_11_check_0 :
    packed_5_11_rows_0.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

private def packed_5_11_rows_1 : List (Nat × Nat) := [(567212642401,5), (567212642402,5), (567209494593,5), (567212673089,5), (567212675137,5), (567212675138,5), (567242000449,5), (567246194753,5), (567246196801,5), (567246196802,5), (567342598177,5), (567346792481,5)]

private theorem packed_5_11_check_1 :
    packed_5_11_rows_1.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

private def packed_5_11_rows_2 : List (Nat × Nat) := [(567346858017,5), (567346858049,5), (567376152609,5), (567380346913,5), (567380412449,5), (563987155009,2), (567376152641,82), (567380346945,82), (563987220545,3), (567376218177,83), (563991414849,4), (567380412481,5)]

private theorem packed_5_11_check_2 :
    packed_5_11_rows_2.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

private def packed_5_11_rows_3 : List (Nat × Nat) := [(567486318657,5), (567376152608,5), (567380543553,84), (567486449729,5), (567380346912,5), (567380414529,83), (567380545601,84), (567486451777,5), (567380412448,5), (567380412482,82), (567380414530,83), (567380545602,84)]

private theorem packed_5_11_check_3 :
    packed_5_11_rows_3.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

private def packed_5_11_rows_4 : List (Nat × Nat) := [(567486451778,5), (567380412480,5), (635927922721,5), (635932117025,5), (635932119073,5), (635932119105,5), (567212642403,5), (567212675170,5), (567246196834,5), (567346859073,5), (567380413505,5), (567380413506,82)]

private theorem packed_5_11_check_4 :
    packed_5_11_rows_4.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

private def packed_5_11_rows_5 : List (Nat × Nat) := [(567380414562,83), (567380545634,84), (567486451810,5), (567380413504,5), (635932119137,5), (567212676162,5), (567246229570,5), (567346890817,5), (567380445249,5), (567380445250,82), (567380447298,83), (567380546626,84)]

private theorem packed_5_11_check_5 :
    packed_5_11_rows_5.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

private def packed_5_11_rows_6 : List (Nat × Nat) := [(567486452802,5), (567380445248,5), (635932151873,5), (567247245378,5), (567347906625,5), (567381461057,5), (567381461058,82), (567381463106,83), (567381594178,84), (567486484546,5), (567381461056,5), (635965673537,5)]

private theorem packed_5_11_check_6 :
    packed_5_11_rows_6.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

private def packed_5_11_rows_7 : List (Nat × Nat) := [(567350986785,5), (567384541217,5), (567384541249,82), (567384606785,83), (567384737857,84), (567486580801,5), (567384541216,5), (636066334753,5), (567385589793,81), (567385589825,82), (567385655361,83), (567385786433,84)]

private theorem packed_5_11_check_7 :
    packed_5_11_rows_7.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

private def packed_5_11_rows_8 : List (Nat × Nat) := [(567486613569,5), (567385589792,5), (567385589826,82), (567385655362,1330), (567385786434,1346), (567486613570,82), (567385589824,82), (567385657410,83), (567385788482,1347), (567486615618,83), (567385655360,83), (567385792578,84)]

private theorem packed_5_11_check_8 :
    packed_5_11_rows_8.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

private def packed_5_11_rows_9 : List (Nat × Nat) := [(567486619714,84), (567385786432,84), (567489770562,6), (567486613568,5), (567385589760,5), (636099889185,5), (636099889217,82), (636099891265,83), (636100022337,84), (636205928513,5), (636099889184,5), (638079602721,5)]

private theorem packed_5_11_check_9 :
    packed_5_11_rows_9.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by decide +kernel

def packed_5_11_blocks : List (List (Nat × Nat)) := [
  packed_5_11_rows_0,
  packed_5_11_rows_1,
  packed_5_11_rows_2,
  packed_5_11_rows_3,
  packed_5_11_rows_4,
  packed_5_11_rows_5,
  packed_5_11_rows_6,
  packed_5_11_rows_7,
  packed_5_11_rows_8,
  packed_5_11_rows_9]

theorem packed_5_11_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_11_blocks.flatten) :
    packedCutCheck 5 14240144 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 14240144 z.1 z.2) = true := by
    simp only [packed_5_11_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_5_11_check_0
    · exact packed_5_11_check_1
    · exact packed_5_11_check_2
    · exact packed_5_11_check_3
    · exact packed_5_11_check_4
    · exact packed_5_11_check_5
    · exact packed_5_11_check_6
    · exact packed_5_11_check_7
    · exact packed_5_11_check_8
    · exact packed_5_11_check_9
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_11_checked
end Erdos151.Order67.RankTwelveSupport
