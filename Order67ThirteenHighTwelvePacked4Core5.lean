import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_5_rows_0 : List (Nat × Nat) := [(4537701139489,5), (8935747650593,5), (9073186604065,5), (8937895134241,5), (9075334087713,10), (9075401196577,5), (4537702188065,18), (8935748699169,18), (9073187652641,33), (4539849671713,19), (8937896182817,1), (4537701139488,1)]

private theorem packed_4_5_check_0 :
    packed_4_5_rows_0.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_1 : List (Nat × Nat) := [(9075335136289,1), (8935747650592,1), (9079630103585,65), (9073186604064,1), (8937963291681,19), (9075402245153,1), (8937895134240,1), (9079697212449,65), (9075334087712,1), (9075404342305,49), (9079699309601,65), (9075401196576,1)]

private theorem packed_4_5_check_1 :
    packed_4_5_rows_1.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_2 : List (Nat × Nat) := [(4537702220833,33), (8935748731937,33), (9073187685409,33), (4539849704481,801), (8937896215585,33), (4537702188064,33), (9075335169057,33), (8935748699168,33), (9079630136353,1057), (9073187652640,33), (4539916813345,49), (8937963324449,49)]

private theorem packed_4_5_check_2 :
    packed_4_5_rows_2.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_3 : List (Nat × Nat) := [(4539849671712,49), (9075402277921,1), (8937896182816,1), (4537701139456,1), (9079697245217,65), (9075335136288,1), (8935747650560,1), (9079831462945,65), (9079630103584,65), (9073186604032,1), (8937965421601,49), (9075404375073,49)]

private theorem packed_4_5_check_3 :
    packed_4_5_rows_3.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_4 : List (Nat × Nat) := [(8937963291680,49), (9079699342369,65), (9075402245152,1), (8937895134208,1), (9079833560097,65), (9079697212448,65), (9075334087680,1), (9075404440609,49), (9079699407905,1073), (9075404342304,49), (9079833625633,65), (9079699309600,65)]

private theorem packed_4_5_check_4 :
    packed_4_5_rows_4.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_5 : List (Nat × Nat) := [(9075401196544,1), (4537702221857,5), (8935748732961,5), (9073187686433,5), (4539849705505,50), (8937896216609,2), (4537702220832,2), (9075335170081,2), (8935748731936,2), (9079630137377,36), (9073187685408,2), (4539916814369,50)]

private theorem packed_4_5_check_5 :
    packed_4_5_rows_5.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_6 : List (Nat × Nat) := [(8937963325473,50), (4539849704480,50), (9075402278945,2), (8937896215584,2), (4537702188032,2), (9079697246241,66), (9075335169056,2), (8935748699136,2), (9079831463969,66), (9079630136352,66), (9073187652608,2), (4539918911521,5)]

private theorem packed_4_5_check_6 :
    packed_4_5_rows_6.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_7 : List (Nat × Nat) := [(8937965422625,3), (4539916813344,3), (9075404376097,3), (8937963324448,3), (4539849671680,3), (9079699343393,4), (9079833561121,4), (9079697245216,4), (9079837755425,5), (9079831462944,4), (9079630103552,4), (8937965488161,5)]

private theorem packed_4_5_check_7 :
    packed_4_5_rows_7.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_8 : List (Nat × Nat) := [(9075404441633,3), (8937965421600,3), (9079699408929,67), (9075404375072,3), (8937963291648,3), (9079833626657,4), (9079699342368,4), (9079837820961,5), (9079833560096,4), (9079697212416,4), (9075404443681,5), (9079699410977,52)]

private theorem packed_4_5_check_8 :
    packed_4_5_rows_8.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_9 : List (Nat × Nat) := [(9075404440608,3), (9079833628705,67), (9079699407904,67), (9075404342272,3), (9079837823009,5), (9079833625632,4), (9079699309568,4), (8937896216641,5), (9075335170113,5), (8937963325505,50), (9075402278977,2), (8937896216608,2)]

private theorem packed_4_5_check_9 :
    packed_4_5_rows_9.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_10 : List (Nat × Nat) := [(9079697246273,36), (9075335170080,2), (8937965422657,50), (9075404376129,50), (8937963325472,50), (9079699343425,66), (9075402278944,2), (8937896215552,2), (9079833561153,66), (9079697246240,66), (9075335169024,2), (8937965488193,5)]

private theorem packed_4_5_check_10 :
    packed_4_5_rows_10.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_11 : List (Nat × Nat) := [(9075404441665,3), (8937965422624,3), (9079699408961,67), (9075404376096,3), (8937963324416,3), (9079833626689,4), (9079699343392,4), (9079837820993,5), (9079833561120,4), (9079697245184,4), (9075404443713,5), (9079699411009,52)]

private theorem packed_4_5_check_11 :
    packed_4_5_rows_11.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_12 : List (Nat × Nat) := [(9075404441632,3), (9079833628737,67), (9079699408928,67), (9075404375040,3), (9079837823041,5), (9079833626656,4), (9079699342336,4), (9075402278978,5), (9075404376130,50), (9079699343426,66), (9075402278976,2), (9075404441666,50)]

private theorem packed_4_5_check_12 :
    packed_4_5_rows_12.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_13 : List (Nat × Nat) := [(9079699408962,1074), (9075404376128,50), (9079833626690,66), (9079699343424,66), (9075402278912,2), (9075404443714,5), (9079699411010,67), (9075404441664,3), (9079833628738,67), (9079699408960,67), (9075404376064,3), (9079837823042,5)]

private theorem packed_4_5_check_13 :
    packed_4_5_rows_13.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_14 : List (Nat × Nat) := [(9079833626688,4), (9079699343360,4), (9006614610977,5), (9077481571361,5), (9077548680225,5), (9006615659553,18), (9077482619937,18), (9006682768417,19), (9077549728801,1), (9006614610976,1), (9079764321313,65), (9077481571360,1)]

private theorem packed_4_5_check_14 :
    packed_4_5_rows_14.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_15 : List (Nat × Nat) := [(9077551825953,19), (9079766418465,65), (9077548680224,1), (9006615692321,33), (9077482652705,33), (9006682801185,801), (9077549761569,33), (9006615659552,33), (9079764354081,1057), (9077482619936,33), (9006684898337,49), (9077551858721,49)]

private theorem packed_4_5_check_15 :
    packed_4_5_rows_15.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_16 : List (Nat × Nat) := [(9006682768416,49), (9079766451233,65), (9077549728800,1), (9006614610944,1), (9079835657249,65), (9079764321312,65), (9077481571328,1), (9077551924257,49), (9079766516769,1073), (9077551825952,49), (9079835722785,65), (9079766418464,65)]

private theorem packed_4_5_check_16 :
    packed_4_5_rows_16.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_17 : List (Nat × Nat) := [(9077548680192,1), (9006615693345,5), (9077482653729,5), (9006682802209,50), (9077549762593,2), (9006615692320,2), (9079764355105,66), (9077482652704,2), (9006684899361,50), (9077551859745,50), (9006682801184,50), (9079766452257,66)]

private theorem packed_4_5_check_17 :
    packed_4_5_rows_17.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_18 : List (Nat × Nat) := [(9077549761568,2), (9006615659520,2), (9079835658273,66), (9079764354080,66), (9077482619904,2), (9006684964897,5), (9077551925281,3), (9006684898336,3), (9079766517793,67), (9077551858720,3), (9006682768384,3), (9079835723809,4)]

private theorem packed_4_5_check_18 :
    packed_4_5_rows_18.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_19 : List (Nat × Nat) := [(9079766451232,4), (9079837886497,5), (9079835657248,4), (9079764321280,4), (9077551927329,5), (9079766519841,67), (9077551924256,3), (9079835725857,67), (9079766516768,67), (9077551825920,3), (9079837888545,5), (9079835722784,4)]

private theorem packed_4_5_check_19 :
    packed_4_5_rows_19.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_20 : List (Nat × Nat) := [(9079766418432,4), (9077549762625,5), (9077551859777,50), (9079766452289,66), (9077549762592,2), (9077551925313,50), (9079766517825,1074), (9077551859744,50), (9079835723841,66), (9079766452256,66), (9077549761536,2), (9077551927361,5)]

private theorem packed_4_5_check_20 :
    packed_4_5_rows_20.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_21 : List (Nat × Nat) := [(9079766519873,67), (9077551925280,3), (9079835725889,67), (9079766517792,67), (9077551858688,3), (9079837888577,5), (9079835723808,4), (9079766451200,4), (10037407810593,5), (10174846764065,5), (10174913872929,5), (10037407843361,33)]

private theorem packed_4_5_check_21 :
    packed_4_5_rows_21.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_22 : List (Nat × Nat) := [(10174846796833,33), (10037474952225,49), (10174913905697,1), (10037407810592,1), (10179208872993,65), (10174846764064,1), (10174916002849,49), (10179210970145,65), (10174913872928,1), (10037407844385,33), (10174846797857,33), (10037474953249,801)]

private theorem packed_4_5_check_22 :
    packed_4_5_rows_22.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_23 : List (Nat × Nat) := [(10174913906721,33), (10037407843360,33), (10179208874017,1057), (10174846796832,33), (10037477050401,49), (10174916003873,49), (10037474952224,49), (10179210971169,65), (10174913905696,1), (10037407810560,1), (10179345188897,65), (10179208872992,65)]

private theorem packed_4_5_check_23 :
    packed_4_5_rows_23.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_24 : List (Nat × Nat) := [(10174846764032,1), (10174916069409,49), (10179211036705,1073), (10174916002848,49), (10179345254433,65), (10179210970144,65), (10174913872896,1), (10037407844417,5), (10174846797889,5), (10037474953281,50), (10174913906753,2), (10037407844384,2)]

private theorem packed_4_5_check_24 :
    packed_4_5_rows_24.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_25 : List (Nat × Nat) := [(10179208874049,36), (10174846797856,2), (10037477050433,50), (10174916003905,50), (10037474953248,50), (10179210971201,66), (10174913906720,2), (10037407843328,2), (10179345188929,66), (10179208874016,66), (10174846796800,2), (10037477115969,5)]

private theorem packed_4_5_check_25 :
    packed_4_5_rows_25.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_26 : List (Nat × Nat) := [(10174916069441,3), (10037477050400,3), (10179211036737,67), (10174916003872,3), (10037474952192,3), (10179345254465,4), (10179210971168,4), (10179349448769,5), (10179345188896,4), (10179208872960,4), (10174916071489,5), (10179211038785,52)]

private theorem packed_4_5_check_26 :
    packed_4_5_rows_26.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_27 : List (Nat × Nat) := [(10174916069408,3), (10179345256513,67), (10179211036704,67), (10174916002816,3), (10179349450817,5), (10179345254432,4), (10179210970112,4), (10174913906754,5), (10174916003906,50), (10179210971202,36), (10174913906752,2), (10174916069442,50)]

private theorem packed_4_5_check_27 :
    packed_4_5_rows_27.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_28 : List (Nat × Nat) := [(10179211036738,1074), (10174916003904,50), (10179345254466,66), (10179210971200,66), (10174913906688,2), (10174916071490,5), (10179211038786,52), (10174916069440,3), (10179345256514,67), (10179211036736,67), (10174916003840,3), (10179349450818,5)]

private theorem packed_4_5_check_28 :
    packed_4_5_rows_28.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_29 : List (Nat × Nat) := [(10179345254464,4), (10179210971136,4), (9077615789089,5), (9077616837665,18), (9077618934817,19), (9079768515617,65), (9077615789088,1), (9077616870433,33), (9077618967585,801), (9079768548385,1057), (9077616837664,33), (9077619033121,49)]

private theorem packed_4_5_check_29 :
    packed_4_5_rows_29.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_30 : List (Nat × Nat) := [(9079768613921,1073), (9077618934816,49), (9079835788321,65), (9079768515616,65), (9077615789056,1), (9077616871457,5), (9077618968609,50), (9079768549409,66), (9077616870432,2), (9077619034145,50), (9079768614945,1074), (9077618967584,50)]

private theorem packed_4_5_check_30 :
    packed_4_5_rows_30.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_31 : List (Nat × Nat) := [(9079835789345,66), (9079768548384,66), (9077616837632,2), (9077619036193,5), (9079768616993,67), (9077619033120,3), (9079835791393,67), (9079768613920,67), (9077618934784,3), (9079837890593,5), (9079835788320,4), (9079768515584,4)]

private theorem packed_4_5_check_31 :
    packed_4_5_rows_31.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_32 : List (Nat × Nat) := [(10177061356577,5), (10177061389345,33), (10177063486497,49), (10179278079009,65), (10177061356576,1), (10177061390369,33), (10177063487521,801), (10179278080033,1057), (10177061389344,33), (10177063553057,49), (10179278145569,1073), (10177063486496,49)]

private theorem packed_4_5_check_32 :
    packed_4_5_rows_32.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_33 : List (Nat × Nat) := [(10179347351585,65), (10179278079008,65), (10177061356544,1), (10177061390401,5), (10177063487553,50), (10179278080065,66), (10177061390368,2), (10177063553089,50), (10179278145601,1074), (10177063487520,50), (10179347351617,66), (10179278080032,66)]

private theorem packed_4_5_check_33 :
    packed_4_5_rows_33.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_34 : List (Nat × Nat) := [(10177061389312,2), (10177063555137,5), (10179278147649,67), (10177063553056,3), (10179347353665,67), (10179278145568,67), (10177063486464,3), (10179349516353,5), (10179347351584,4), (10179278078976,4), (10209273644065,5), (10209273645089,33)]

private theorem packed_4_5_check_34 :
    packed_4_5_rows_34.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_35 : List (Nat × Nat) := [(10209275742241,49), (10213570709537,65), (10209273644064,1), (10209273645121,33), (10209275742273,801), (10213570709569,1057), (10209273645088,33), (10209275807809,49), (10213570775105,1073), (10209275742240,49), (10213704992833,65), (10213570709536,65)]

private theorem packed_4_5_check_35 :
    packed_4_5_rows_35.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_36 : List (Nat × Nat) := [(10209273644032,1), (10209273645122,5), (10209275742274,50), (10213570709570,36), (10209273645120,2), (10209275807810,50), (10213570775106,1074), (10209275742272,50), (10213704992834,66), (10213570709568,66), (10209273645056,2), (10209275809858,5)]

private theorem packed_4_5_check_36 :
    packed_4_5_rows_36.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

private def packed_4_5_rows_37 : List (Nat × Nat) := [(10213570777154,52), (10209275807808,3), (10213704994882,67), (10213570775104,67), (10209275742208,3), (10213709189186,5), (10213704992832,4), (10213570709504,4)]

private theorem packed_4_5_check_37 :
    packed_4_5_rows_37.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by decide +kernel

def packed_4_5_blocks : List (List (Nat × Nat)) := [
  packed_4_5_rows_0,
  packed_4_5_rows_1,
  packed_4_5_rows_2,
  packed_4_5_rows_3,
  packed_4_5_rows_4,
  packed_4_5_rows_5,
  packed_4_5_rows_6,
  packed_4_5_rows_7,
  packed_4_5_rows_8,
  packed_4_5_rows_9,
  packed_4_5_rows_10,
  packed_4_5_rows_11,
  packed_4_5_rows_12,
  packed_4_5_rows_13,
  packed_4_5_rows_14,
  packed_4_5_rows_15,
  packed_4_5_rows_16,
  packed_4_5_rows_17,
  packed_4_5_rows_18,
  packed_4_5_rows_19,
  packed_4_5_rows_20,
  packed_4_5_rows_21,
  packed_4_5_rows_22,
  packed_4_5_rows_23,
  packed_4_5_rows_24,
  packed_4_5_rows_25,
  packed_4_5_rows_26,
  packed_4_5_rows_27,
  packed_4_5_rows_28,
  packed_4_5_rows_29,
  packed_4_5_rows_30,
  packed_4_5_rows_31,
  packed_4_5_rows_32,
  packed_4_5_rows_33,
  packed_4_5_rows_34,
  packed_4_5_rows_35,
  packed_4_5_rows_36,
  packed_4_5_rows_37]

theorem packed_4_5_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_5_blocks.flatten) :
    packedCutCheck 4 206118 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 206118 z.1 z.2) = true := by
    simp only [packed_4_5_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_5_check_0
    · exact packed_4_5_check_1
    · exact packed_4_5_check_2
    · exact packed_4_5_check_3
    · exact packed_4_5_check_4
    · exact packed_4_5_check_5
    · exact packed_4_5_check_6
    · exact packed_4_5_check_7
    · exact packed_4_5_check_8
    · exact packed_4_5_check_9
    · exact packed_4_5_check_10
    · exact packed_4_5_check_11
    · exact packed_4_5_check_12
    · exact packed_4_5_check_13
    · exact packed_4_5_check_14
    · exact packed_4_5_check_15
    · exact packed_4_5_check_16
    · exact packed_4_5_check_17
    · exact packed_4_5_check_18
    · exact packed_4_5_check_19
    · exact packed_4_5_check_20
    · exact packed_4_5_check_21
    · exact packed_4_5_check_22
    · exact packed_4_5_check_23
    · exact packed_4_5_check_24
    · exact packed_4_5_check_25
    · exact packed_4_5_check_26
    · exact packed_4_5_check_27
    · exact packed_4_5_check_28
    · exact packed_4_5_check_29
    · exact packed_4_5_check_30
    · exact packed_4_5_check_31
    · exact packed_4_5_check_32
    · exact packed_4_5_check_33
    · exact packed_4_5_check_34
    · exact packed_4_5_check_35
    · exact packed_4_5_check_36
    · exact packed_4_5_check_37
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_5_checked
end Erdos151.Order67.RankTwelveSupport
