import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_4_rows_0 : List (Nat × Nat) := [(4537701139489,1), (8935747650593,1), (9073186604065,1), (8937895134241,1), (9075334087713,1), (9075401196577,1), (4537702188065,1), (8935748699169,1), (9073187652641,1), (4539849671713,49), (8937896182817,1), (4537701139488,1)]

private theorem packed_4_4_check_0 :
    packed_4_4_rows_0.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_1 : List (Nat × Nat) := [(9075335136289,1), (8935747650592,1), (9079630103585,65), (9073186604064,1), (8937963291681,49), (9075402245153,1), (8937895134240,1), (9079697212449,65), (9075334087712,1), (9075404342305,49), (9079699309601,65), (9075401196576,1)]

private theorem packed_4_4_check_1 :
    packed_4_4_rows_1.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_2 : List (Nat × Nat) := [(4537702220833,2), (8935748731937,2), (9073187685409,2), (4539849704481,3), (9079630136353,4), (4539916813345,3), (8937963324449,3), (4539849671712,3), (9079697245217,4), (9079831462945,4), (9079630103584,4), (8937965421601,3)]

private theorem packed_4_4_check_2 :
    packed_4_4_rows_2.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_3 : List (Nat × Nat) := [(9075404375073,3), (8937963291680,3), (9079699342369,4), (9079833560097,4), (9079697212448,4), (9075404440609,3), (9079699407905,67), (9075404342304,3), (9079833625633,4), (9079699309600,4), (4537702221857,2), (8935748732961,2)]

private theorem packed_4_4_check_3 :
    packed_4_4_rows_3.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_4 : List (Nat × Nat) := [(9073187686433,2), (4539849705505,50), (8937896216609,2), (4537702220832,2), (9075335170081,2), (8935748731936,2), (9079630137377,66), (9073187685408,2), (4539916814369,3), (8937963325473,3), (4539849704480,3), (9079697246241,4)]

private theorem packed_4_4_check_4 :
    packed_4_4_rows_4.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_5 : List (Nat × Nat) := [(9079831463969,4), (9079630136352,4), (4539918911521,5), (8937965422625,3), (4539916813344,3), (9075404376097,3), (8937963324448,3), (4539849671680,3), (9079699343393,4), (9079833561121,4), (9079697245216,4), (9079837755425,7)]

private theorem packed_4_4_check_5 :
    packed_4_4_rows_5.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_6 : List (Nat × Nat) := [(9079831462944,4), (9079630103552,4), (8937965488161,5), (9075404441633,3), (8937965421600,3), (9079699408929,67), (9075404375072,3), (8937963291648,3), (9079833626657,4), (9079699342368,4), (9079837820961,7), (9079833560096,4)]

private theorem packed_4_4_check_6 :
    packed_4_4_rows_6.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_7 : List (Nat × Nat) := [(9079697212416,4), (9075404443681,5), (9079699410977,52), (9075404440608,3), (9079833628705,67), (9079699407904,67), (9075404342272,3), (9079837823009,5), (9079833625632,4), (9079699309568,4), (8937896216641,2), (9075335170113,2)]

private theorem packed_4_4_check_7 :
    packed_4_4_rows_7.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_8 : List (Nat × Nat) := [(8937963325505,50), (9075402278977,2), (8937896216608,2), (9079697246273,66), (9075335170080,2), (8937965422657,3), (9075404376129,3), (8937963325472,3), (9079699343425,4), (9079833561153,4), (9079697246240,4), (8937965488193,5)]

private theorem packed_4_4_check_8 :
    packed_4_4_rows_8.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_9 : List (Nat × Nat) := [(9075404441665,3), (8937965422624,3), (9079699408961,67), (9075404376096,3), (8937963324416,3), (9079833626689,4), (9079699343392,4), (9079837820993,5), (9079833561120,4), (9079697245184,4), (9075404443713,5), (9079699411009,67)]

private theorem packed_4_4_check_9 :
    packed_4_4_rows_9.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_10 : List (Nat × Nat) := [(9075404441632,3), (9079833628737,67), (9079699408928,67), (9075404375040,3), (9079837823041,5), (9079833626656,4), (9079699342336,4), (9075402278978,2), (9075404376130,50), (9079699343426,66), (9075402278976,2), (9075404441666,3)]

private theorem packed_4_4_check_10 :
    packed_4_4_rows_10.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_11 : List (Nat × Nat) := [(9079699408962,67), (9075404376128,3), (9079833626690,4), (9079699343424,4), (9075404443714,5), (9079699411010,67), (9075404441664,3), (9079833628738,67), (9079699408960,67), (9075404376064,3), (9079837823042,5), (9079833626688,4)]

private theorem packed_4_4_check_11 :
    packed_4_4_rows_11.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_12 : List (Nat × Nat) := [(9079699343360,4), (8937929737249,1), (9075368690721,1), (9075403293729,1), (8937929770017,1), (9075368723489,1), (8937964373025,49), (9075403326497,1), (8937929737248,1), (9079698293793,65), (9075368690720,1), (9075404407841,49)]

private theorem packed_4_4_check_12 :
    packed_4_4_rows_12.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_13 : List (Nat × Nat) := [(9079699375137,65), (9075403293728,1), (8937929771041,2), (9075368724513,2), (8937964374049,3), (9079698294817,4), (8937965455393,3), (9075404408865,3), (8937964373024,3), (9079699376161,4), (9079833593889,4), (9079698293792,4)]

private theorem packed_4_4_check_13 :
    packed_4_4_rows_13.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_14 : List (Nat × Nat) := [(9075404442657,3), (9079699409953,67), (9075404407840,3), (9079833627681,4), (9079699375136,4), (8937929771073,2), (9075368724545,2), (8937964374081,50), (9075403327553,2), (8937929771040,2), (9079698294849,66), (9075368724512,2)]

private theorem packed_4_4_check_14 :
    packed_4_4_rows_14.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_15 : List (Nat × Nat) := [(8937965455425,3), (9075404408897,3), (8937964374048,3), (9079699376193,4), (9079833593921,4), (9079698294816,4), (8937965489217,5), (9075404442689,3), (8937965455392,3), (9079699409985,67), (9075404408864,3), (8937964372992,3)]

private theorem packed_4_4_check_15 :
    packed_4_4_rows_15.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_16 : List (Nat × Nat) := [(9079833627713,4), (9079699376160,4), (9079837822017,6), (9079833593888,4), (9079698293760,4), (9075404443745,5), (9079699411041,52), (9075404442656,3), (9079833628769,67), (9079699409952,67), (9075404407808,3), (9079837823073,5)]

private theorem packed_4_4_check_16 :
    packed_4_4_rows_16.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_17 : List (Nat × Nat) := [(9079833627680,4), (9079699375104,4), (9075403327554,2), (9075404408898,50), (9079699376194,66), (9075403327552,2), (9075404442690,3), (9079699409986,67), (9075404408896,3), (9079833627714,4), (9079699376192,4), (9075404443746,5)]

private theorem packed_4_4_check_17 :
    packed_4_4_rows_17.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_18 : List (Nat × Nat) := [(9079699411042,67), (9075404442688,3), (9079833628770,67), (9079699409984,67), (9075404408832,3), (9079837823074,5), (9079833627712,4), (9079699376128,4), (9006614610977,1), (9077481571361,1), (9077548680225,1), (9006615659553,1)]

private theorem packed_4_4_check_18 :
    packed_4_4_rows_18.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_19 : List (Nat × Nat) := [(9077482619937,1), (9006682768417,49), (9077549728801,1), (9006614610976,1), (9079764321313,65), (9077481571360,1), (9077551825953,49), (9079766418465,65), (9077548680224,1), (9006615692321,2), (9077482652705,2), (9006682801185,3)]

private theorem packed_4_4_check_19 :
    packed_4_4_rows_19.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_20 : List (Nat × Nat) := [(9079764354081,4), (9006684898337,3), (9077551858721,3), (9006682768416,3), (9079766451233,4), (9079835657249,4), (9079764321312,4), (9077551924257,3), (9079766516769,67), (9077551825952,3), (9079835722785,4), (9079766418464,4)]

private theorem packed_4_4_check_20 :
    packed_4_4_rows_20.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_21 : List (Nat × Nat) := [(9006615693345,2), (9077482653729,2), (9006682802209,50), (9077549762593,2), (9006615692320,2), (9079764355105,66), (9077482652704,2), (9006684899361,3), (9077551859745,3), (9006682801184,3), (9079766452257,4), (9079835658273,4)]

private theorem packed_4_4_check_21 :
    packed_4_4_rows_21.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_22 : List (Nat × Nat) := [(9079764354080,4), (9006684964897,5), (9077551925281,3), (9006684898336,3), (9079766517793,67), (9077551858720,3), (9006682768384,3), (9079835723809,4), (9079766451232,4), (9079837886497,7), (9079835657248,4), (9079764321280,4)]

private theorem packed_4_4_check_22 :
    packed_4_4_rows_22.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_23 : List (Nat × Nat) := [(9077551927329,5), (9079766519841,52), (9077551924256,3), (9079835725857,67), (9079766516768,67), (9077551825920,3), (9079837888545,5), (9079835722784,4), (9079766418432,4), (9077549762625,2), (9077551859777,50), (9079766452289,66)]

private theorem packed_4_4_check_23 :
    packed_4_4_rows_23.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_24 : List (Nat × Nat) := [(9077549762592,2), (9077551925313,3), (9079766517825,67), (9077551859744,3), (9079835723841,4), (9079766452256,4), (9077551927361,5), (9079766519873,67), (9077551925280,3), (9079835725889,67), (9079766517792,67), (9077551858688,3)]

private theorem packed_4_4_check_24 :
    packed_4_4_rows_24.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_25 : List (Nat × Nat) := [(9079837888577,5), (9079835723808,4), (9079766451200,4), (10037407810593,1), (10174846764065,1), (10174913872929,1), (10037407843361,1), (10174846796833,1), (10037474952225,49), (10174913905697,1), (10037407810592,1), (10179208872993,65)]

private theorem packed_4_4_check_25 :
    packed_4_4_rows_25.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_26 : List (Nat × Nat) := [(10174846764064,1), (10174916002849,49), (10179210970145,65), (10174913872928,1), (10037407844385,2), (10174846797857,2), (10037474953249,3), (10179208874017,4), (10037477050401,3), (10174916003873,3), (10037474952224,3), (10179210971169,4)]

private theorem packed_4_4_check_26 :
    packed_4_4_rows_26.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_27 : List (Nat × Nat) := [(10179345188897,4), (10179208872992,4), (10174916069409,3), (10179211036705,67), (10174916002848,3), (10179345254433,4), (10179210970144,4), (10037407844417,2), (10174846797889,2), (10037474953281,50), (10174913906753,2), (10037407844384,2)]

private theorem packed_4_4_check_27 :
    packed_4_4_rows_27.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_28 : List (Nat × Nat) := [(10179208874049,66), (10174846797856,2), (10037477050433,3), (10174916003905,3), (10037474953248,3), (10179210971201,4), (10179345188929,4), (10179208874016,4), (10037477115969,5), (10174916069441,3), (10037477050400,3), (10179211036737,67)]

private theorem packed_4_4_check_28 :
    packed_4_4_rows_28.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_29 : List (Nat × Nat) := [(10174916003872,3), (10037474952192,3), (10179345254465,4), (10179210971168,4), (10179349448769,6), (10179345188896,4), (10179208872960,4), (10174916071489,5), (10179211038785,52), (10174916069408,3), (10179345256513,67), (10179211036704,67)]

private theorem packed_4_4_check_29 :
    packed_4_4_rows_29.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_30 : List (Nat × Nat) := [(10174916002816,3), (10179349450817,6), (10179345254432,4), (10179210970112,4), (10174913906754,2), (10174916003906,50), (10179210971202,66), (10174913906752,2), (10174916069442,3), (10179211036738,67), (10174916003904,3), (10179345254466,4)]

private theorem packed_4_4_check_30 :
    packed_4_4_rows_30.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_31 : List (Nat × Nat) := [(10179210971200,4), (10174916071490,5), (10179211038786,67), (10174916069440,3), (10179345256514,67), (10179211036736,67), (10174916003840,3), (10179349450818,5), (10179345254464,4), (10179210971136,4), (9075403359265,1), (9075403360289,1)]

private theorem packed_4_4_check_31 :
    packed_4_4_rows_31.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_32 : List (Nat × Nat) := [(9075404409889,49), (9079699377185,65), (9075403359264,1), (9075403360321,2), (9075404409921,3), (9079699377217,4), (9075404442721,3), (9079699410017,67), (9075404409888,3), (9079833627745,4), (9079699377184,4), (9075403360322,2)]

private theorem packed_4_4_check_32 :
    packed_4_4_rows_32.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_33 : List (Nat × Nat) := [(9075404409922,50), (9079699377218,66), (9075403360320,2), (9075404442722,3), (9079699410018,67), (9075404409920,3), (9079833627746,4), (9079699377216,4), (9075404443747,7), (9079699411043,52), (9075404442720,3), (9079833628771,67)]

private theorem packed_4_4_check_33 :
    packed_4_4_rows_33.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_34 : List (Nat × Nat) := [(9079699410016,67), (9075404409856,3), (9079837823075,7), (9079833627744,4), (9079699377152,4), (9077550777377,1), (9077550810145,1), (9077551891489,49), (9079766484001,65), (9077550777376,1), (9077550811169,2), (9077551892513,3)]

private theorem packed_4_4_check_34 :
    packed_4_4_rows_34.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_35 : List (Nat × Nat) := [(9079766485025,4), (9077551926305,3), (9079766518817,67), (9077551891488,3), (9079835724833,4), (9079766484000,4), (9077550811201,2), (9077551892545,50), (9079766485057,66), (9077550811168,2), (9077551926337,3), (9079766518849,67)]

private theorem packed_4_4_check_35 :
    packed_4_4_rows_35.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_36 : List (Nat × Nat) := [(9077551892512,3), (9079835724865,4), (9079766485024,4), (9077551927393,5), (9079766519905,52), (9077551926304,3), (9079835725921,67), (9079766518816,67), (9077551891456,3), (9079837888609,5), (9079835724832,4), (9079766483968,4)]

private theorem packed_4_4_check_36 :
    packed_4_4_rows_36.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_37 : List (Nat × Nat) := [(10174914954273,1), (10174914955297,1), (10174916036641,49), (10179211003937,65), (10174914954272,1), (10174914955329,2), (10174916036673,3), (10179211003969,4), (10174916070465,3), (10179211037761,67), (10174916036640,3), (10179345255489,4)]

private theorem packed_4_4_check_37 :
    packed_4_4_rows_37.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_38 : List (Nat × Nat) := [(10179211003936,4), (10174914955330,2), (10174916036674,50), (10179211003970,66), (10174914955328,2), (10174916070466,3), (10179211037762,67), (10174916036672,3), (10179345255490,4), (10179211003968,4), (10174916071522,5), (10179211038818,52)]

private theorem packed_4_4_check_38 :
    packed_4_4_rows_38.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_39 : List (Nat × Nat) := [(10174916070464,3), (10179345256546,67), (10179211037760,67), (10174916036608,3), (10179349450850,5), (10179345255488,4), (10179211003904,4), (9077615789089,1), (9077616837665,1), (9077618934817,49), (9079768515617,65), (9077615789088,1)]

private theorem packed_4_4_check_39 :
    packed_4_4_rows_39.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_40 : List (Nat × Nat) := [(9077616870433,2), (9077618967585,3), (9079768548385,4), (9077619033121,3), (9079768613921,67), (9077618934816,3), (9079835788321,4), (9079768515616,4), (9077616871457,2), (9077618968609,50), (9079768549409,66), (9077616870432,2)]

private theorem packed_4_4_check_40 :
    packed_4_4_rows_40.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_41 : List (Nat × Nat) := [(9077619034145,3), (9079768614945,67), (9077618967584,3), (9079835789345,4), (9079768548384,4), (9077619036193,5), (9079768616993,67), (9077619033120,3), (9079835791393,67), (9079768613920,67), (9077618934784,3), (9079837890593,5)]

private theorem packed_4_4_check_41 :
    packed_4_4_rows_41.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_42 : List (Nat × Nat) := [(9079835788320,4), (9079768515584,4), (10177061356577,1), (10177061389345,1), (10177063486497,49), (10179278079009,65), (10177061356576,1), (10177061390369,2), (10177063487521,3), (10179278080033,4), (10177063553057,3), (10179278145569,67)]

private theorem packed_4_4_check_42 :
    packed_4_4_rows_42.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_43 : List (Nat × Nat) := [(10177063486496,3), (10179347351585,4), (10179278079008,4), (10177061390401,2), (10177063487553,50), (10179278080065,66), (10177061390368,2), (10177063553089,3), (10179278145601,67), (10177063487520,3), (10179347351617,4), (10179278080032,4)]

private theorem packed_4_4_check_43 :
    packed_4_4_rows_43.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_44 : List (Nat × Nat) := [(10177063555137,5), (10179278147649,52), (10177063553056,3), (10179347353665,67), (10179278145568,67), (10177063486464,3), (10179349516353,6), (10179347351584,4), (10179278078976,4), (10209273644065,1), (10209273645089,1), (10209275742241,49)]

private theorem packed_4_4_check_44 :
    packed_4_4_rows_44.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_45 : List (Nat × Nat) := [(10213570709537,65), (10209273644064,1), (10209273645121,2), (10209275742273,3), (10213570709569,4), (10209275807809,3), (10213570775105,67), (10209275742240,3), (10213704992833,4), (10213570709536,4), (10209273645122,2), (10209275742274,50)]

private theorem packed_4_4_check_45 :
    packed_4_4_rows_45.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_46 : List (Nat × Nat) := [(10213570709570,66), (10209273645120,2), (10209275807810,3), (10213570775106,67), (10209275742272,3), (10213704992834,4), (10213570709568,4), (10209275809858,5), (10213570777154,52), (10209275807808,3), (10213704994882,67), (10213570775104,67)]

private theorem packed_4_4_check_46 :
    packed_4_4_rows_46.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

private def packed_4_4_rows_47 : List (Nat × Nat) := [(10209275742208,3), (10213709189186,5), (10213704992832,4), (10213570709504,4)]

private theorem packed_4_4_check_47 :
    packed_4_4_rows_47.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by decide +kernel

def packed_4_4_blocks : List (List (Nat × Nat)) := [
  packed_4_4_rows_0,
  packed_4_4_rows_1,
  packed_4_4_rows_2,
  packed_4_4_rows_3,
  packed_4_4_rows_4,
  packed_4_4_rows_5,
  packed_4_4_rows_6,
  packed_4_4_rows_7,
  packed_4_4_rows_8,
  packed_4_4_rows_9,
  packed_4_4_rows_10,
  packed_4_4_rows_11,
  packed_4_4_rows_12,
  packed_4_4_rows_13,
  packed_4_4_rows_14,
  packed_4_4_rows_15,
  packed_4_4_rows_16,
  packed_4_4_rows_17,
  packed_4_4_rows_18,
  packed_4_4_rows_19,
  packed_4_4_rows_20,
  packed_4_4_rows_21,
  packed_4_4_rows_22,
  packed_4_4_rows_23,
  packed_4_4_rows_24,
  packed_4_4_rows_25,
  packed_4_4_rows_26,
  packed_4_4_rows_27,
  packed_4_4_rows_28,
  packed_4_4_rows_29,
  packed_4_4_rows_30,
  packed_4_4_rows_31,
  packed_4_4_rows_32,
  packed_4_4_rows_33,
  packed_4_4_rows_34,
  packed_4_4_rows_35,
  packed_4_4_rows_36,
  packed_4_4_rows_37,
  packed_4_4_rows_38,
  packed_4_4_rows_39,
  packed_4_4_rows_40,
  packed_4_4_rows_41,
  packed_4_4_rows_42,
  packed_4_4_rows_43,
  packed_4_4_rows_44,
  packed_4_4_rows_45,
  packed_4_4_rows_46,
  packed_4_4_rows_47]

theorem packed_4_4_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_4_blocks.flatten) :
    packedCutCheck 4 206084 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 206084 z.1 z.2) = true := by
    simp only [packed_4_4_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_4_check_0
    · exact packed_4_4_check_1
    · exact packed_4_4_check_2
    · exact packed_4_4_check_3
    · exact packed_4_4_check_4
    · exact packed_4_4_check_5
    · exact packed_4_4_check_6
    · exact packed_4_4_check_7
    · exact packed_4_4_check_8
    · exact packed_4_4_check_9
    · exact packed_4_4_check_10
    · exact packed_4_4_check_11
    · exact packed_4_4_check_12
    · exact packed_4_4_check_13
    · exact packed_4_4_check_14
    · exact packed_4_4_check_15
    · exact packed_4_4_check_16
    · exact packed_4_4_check_17
    · exact packed_4_4_check_18
    · exact packed_4_4_check_19
    · exact packed_4_4_check_20
    · exact packed_4_4_check_21
    · exact packed_4_4_check_22
    · exact packed_4_4_check_23
    · exact packed_4_4_check_24
    · exact packed_4_4_check_25
    · exact packed_4_4_check_26
    · exact packed_4_4_check_27
    · exact packed_4_4_check_28
    · exact packed_4_4_check_29
    · exact packed_4_4_check_30
    · exact packed_4_4_check_31
    · exact packed_4_4_check_32
    · exact packed_4_4_check_33
    · exact packed_4_4_check_34
    · exact packed_4_4_check_35
    · exact packed_4_4_check_36
    · exact packed_4_4_check_37
    · exact packed_4_4_check_38
    · exact packed_4_4_check_39
    · exact packed_4_4_check_40
    · exact packed_4_4_check_41
    · exact packed_4_4_check_42
    · exact packed_4_4_check_43
    · exact packed_4_4_check_44
    · exact packed_4_4_check_45
    · exact packed_4_4_check_46
    · exact packed_4_4_check_47
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_4_checked
end Erdos151.Order67.RankTwelveSupport
