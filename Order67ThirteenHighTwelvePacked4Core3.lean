import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_3_rows_0 : List (Nat × Nat) := [(4537701139489,1), (8935747650593,1), (9073186604065,1), (8937895134241,1), (9075334087713,1), (9075401196577,163), (4537702188065,1), (8935748699169,1), (9073187652641,1), (4539849671713,1), (8937896182817,1), (4537701139488,1)]

private theorem packed_4_3_check_0 :
    packed_4_3_rows_0.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_1 : List (Nat × Nat) := [(9075335136289,1), (8935747650592,1), (9079630103585,1), (9073186604064,1), (8937963291681,1), (9075402245153,1), (8937895134240,1), (9079697212449,1), (9075334087712,1), (9075404342305,1), (9079699309601,1), (9075401196576,1)]

private theorem packed_4_3_check_1 :
    packed_4_3_rows_1.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_2 : List (Nat × Nat) := [(4537702220833,2), (8935748731937,2), (9073187685409,2), (4539916813345,3), (9079831462945,4), (8937965421601,3), (9079833560097,4), (9075404440609,3), (9079833625633,4), (4537702221857,2), (8935748732961,2), (9073187686433,2)]

private theorem packed_4_3_check_2 :
    packed_4_3_rows_2.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_3 : List (Nat × Nat) := [(4539849705505,2), (8937896216609,2), (4537702220832,2), (9075335170081,2), (8935748731936,2), (9079630137377,2), (9073187685408,2), (4539916814369,3), (9079831463969,4), (4539918911521,81), (8937965422625,3), (4539916813344,3)]

private theorem packed_4_3_check_3 :
    packed_4_3_rows_3.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_4 : List (Nat × Nat) := [(9079833561121,4), (9079837755425,81), (9079831462944,4), (8937965488161,3), (9075404441633,3), (8937965421600,3), (9079833626657,4), (9079837820961,4), (9079833560096,4), (9075404443681,3), (9079699410977,3), (9075404440608,3)]

private theorem packed_4_3_check_4 :
    packed_4_3_rows_4.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_5 : List (Nat × Nat) := [(9079833628705,4), (9079837823009,4), (9079833625632,4), (8937896216641,2), (9075335170113,2), (8937963325505,2), (9075402278977,2), (8937896216608,2), (9079697246273,2), (9075335170080,2), (8937965422657,3), (9079833561153,4)]

private theorem packed_4_3_check_5 :
    packed_4_3_rows_5.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_6 : List (Nat × Nat) := [(8937965488193,3), (9075404441665,3), (8937965422624,3), (9079833626689,4), (9079837820993,4), (9079833561120,4), (9075404443713,3), (9079699411009,3), (9075404441632,3), (9079833628737,4), (9079837823041,4), (9079833626656,4)]

private theorem packed_4_3_check_6 :
    packed_4_3_rows_6.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_7 : List (Nat × Nat) := [(9075402278978,163), (9075404376130,2), (9079699343426,2), (9075402278976,2), (9075404441666,3), (9079833626690,4), (9075404443714,3), (9079699411010,3), (9075404441664,3), (9079833628738,4), (9079837823042,4), (9079833626688,4)]

private theorem packed_4_3_check_7 :
    packed_4_3_rows_7.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_8 : List (Nat × Nat) := [(8972255921185,1), (9076408878113,1), (9076475986977,1), (8972255953953,1), (9076408910881,1), (8972323062817,1), (9076476019745,1), (8972255921184,1), (9079730799649,1), (9076408878112,1), (9076478116897,1), (9079732896801,1)]

private theorem packed_4_3_check_8 :
    packed_4_3_rows_8.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_9 : List (Nat × Nat) := [(9076475986976,1), (8972255954977,2), (9076408911905,2), (8972325160993,3), (9079834609697,4), (9076478183457,3), (9079834675233,4), (8972255955009,5), (9076408911937,2), (8972323063873,2), (9076476020801,2), (8972255954976,2)]

private theorem packed_4_3_check_9 :
    packed_4_3_rows_9.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_10 : List (Nat × Nat) := [(9079730800705,2), (9076408911904,2), (8972325161025,3), (9079834609729,4), (8972325226561,3), (9076478183489,3), (8972325160992,3), (9079834675265,4), (9079837853761,4), (9079834609696,4), (9076478185537,3), (9079732965441,3)]

private theorem packed_4_3_check_10 :
    packed_4_3_rows_10.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_11 : List (Nat × Nat) := [(9076478183456,3), (9079834677313,4), (9079837855809,6), (9079834675232,4), (9076476020802,2), (9076478117954,2), (9079732897858,2), (9076476020800,2), (9076478183490,3), (9079834675266,4), (9076478185538,3), (9079732965442,3)]

private theorem packed_4_3_check_11 :
    packed_4_3_rows_11.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_12 : List (Nat × Nat) := [(9076478183488,3), (9079834677314,4), (9079837855810,4), (9079834675264,4), (9006614610977,10), (9077481571361,1), (9077548680225,1), (9006615659553,1), (9077482619937,1), (9006682768417,1), (9077549728801,1), (9006614610976,1)]

private theorem packed_4_3_check_12 :
    packed_4_3_rows_12.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_13 : List (Nat × Nat) := [(9079764321313,1), (9077481571360,1), (9077551825953,1), (9079766418465,1), (9077548680224,1), (9006615692321,2), (9077482652705,2), (9006684898337,3), (9079835657249,4), (9077551924257,3), (9079835722785,4), (9006615693345,2)]

private theorem packed_4_3_check_13 :
    packed_4_3_rows_13.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_14 : List (Nat × Nat) := [(9077482653729,2), (9006682802209,2), (9077549762593,2), (9006615692320,2), (9079764355105,2), (9077482652704,2), (9006684899361,3), (9079835658273,4), (9006684964897,3), (9077551925281,3), (9006684898336,3), (9079835723809,4)]

private theorem packed_4_3_check_14 :
    packed_4_3_rows_14.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_15 : List (Nat × Nat) := [(9079837886497,4), (9079835657248,4), (9077551927329,3), (9079766519841,3), (9077551924256,3), (9079835725857,4), (9079837888545,4), (9079835722784,4), (9077549762625,2), (9077551859777,2), (9079766452289,2), (9077549762592,2)]

private theorem packed_4_3_check_15 :
    packed_4_3_rows_15.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_16 : List (Nat × Nat) := [(9077551925313,3), (9079835723841,4), (9077551927361,3), (9079766519873,3), (9077551925280,3), (9079835725889,4), (9079837888577,5), (9079835723808,4), (10037407810593,1), (10174846764065,1), (10174913872929,1), (10037407843361,1)]

private theorem packed_4_3_check_16 :
    packed_4_3_rows_16.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_17 : List (Nat × Nat) := [(10174846796833,1), (10037474952225,1), (10174913905697,1), (10037407810592,1), (10179208872993,1), (10174846764064,1), (10174916002849,1), (10179210970145,1), (10174913872928,1), (10037407844385,2), (10174846797857,2), (10037477050401,3)]

private theorem packed_4_3_check_17 :
    packed_4_3_rows_17.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_18 : List (Nat × Nat) := [(10179345188897,4), (10174916069409,3), (10179345254433,4), (10037407844417,2), (10174846797889,5), (10037474953281,2), (10174913906753,2), (10037407844384,2), (10179208874049,2), (10174846797856,2), (10037477050433,3), (10179345188929,4)]

private theorem packed_4_3_check_18 :
    packed_4_3_rows_18.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_19 : List (Nat × Nat) := [(10037477115969,3), (10174916069441,3), (10037477050400,3), (10179345254465,4), (10179349448769,4), (10179345188896,4), (10174916071489,6), (10179211038785,3), (10174916069408,3), (10179345256513,4), (10179349450817,4), (10179345254432,4)]

private theorem packed_4_3_check_19 :
    packed_4_3_rows_19.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_20 : List (Nat × Nat) := [(10174913906754,2), (10174916003906,2), (10179210971202,2), (10174913906752,2), (10174916069442,3), (10179345254466,4), (10174916071490,3), (10179211038786,3), (10174916069440,3), (10179345256514,4), (10179349450818,4), (10179345254464,4)]

private theorem packed_4_3_check_20 :
    packed_4_3_rows_20.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_21 : List (Nat × Nat) := [(11136918389793,1), (11274357343265,10), (11274424452129,1), (11136919438369,1), (11274358391841,1), (11136986547233,1), (11274425500705,1), (11136918389792,1), (11278720468001,1), (11274357343264,1), (11274427597857,1), (11278722565153,1)]

private theorem packed_4_3_check_21 :
    packed_4_3_rows_21.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_22 : List (Nat × Nat) := [(11274424452128,1), (11136919471137,2), (11274358424609,2), (11136988677153,3), (11278856815649,4), (11274427696161,3), (11278856881185,4), (11136919472161,2), (11274358425633,2), (11136986581025,2), (11274425534497,2), (11136919471136,2)]

private theorem packed_4_3_check_22 :
    packed_4_3_rows_22.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_23 : List (Nat × Nat) := [(11278720501793,2), (11274358424608,2), (11136988678177,3), (11278856816673,4), (11136988743713,3), (11274427697185,3), (11136988677152,3), (11278856882209,4), (11278861076513,4), (11278856815648,4), (11274427699233,3), (11278722666529,3)]

private theorem packed_4_3_check_23 :
    packed_4_3_rows_23.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_24 : List (Nat × Nat) := [(11274427696160,3), (11278856884257,4), (11278861078561,4), (11278856881184,4), (11274425534529,2), (11274427631681,2), (11278722598977,2), (11274425534496,2), (11274427697217,3), (11278856882241,4), (11274427699265,5), (11278722666561,3)]

private theorem packed_4_3_check_24 :
    packed_4_3_rows_24.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_25 : List (Nat × Nat) := [(11274427697184,3), (11278856884289,4), (11278861078593,4), (11278856882208,4), (9076509574177,1), (9076509575201,1), (9076511672353,1), (9079733946401,1), (9076509574176,1), (9076509575233,2), (9076511737921,3), (9079834708033,4)]

private theorem packed_4_3_check_25 :
    packed_4_3_rows_25.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_26 : List (Nat × Nat) := [(9076509575234,33), (9076511672386,2), (9079733946434,2), (9076509575232,2), (9076511737922,3), (9079834708034,4), (9076511739970,3), (9079734014018,3), (9076511737920,3), (9079834710082,4), (9079837856834,65), (9079834708032,4)]

private theorem packed_4_3_check_26 :
    packed_4_3_rows_26.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_27 : List (Nat × Nat) := [(9077583283233,1), (9077583316001,1), (9077585413153,1), (9079767499809,1), (9077583283232,1), (9077583317025,2), (9077585479713,3), (9079835756577,4), (9077583317057,2), (9077585414209,2), (9079767500865,2), (9077583317024,2)]

private theorem packed_4_3_check_27 :
    packed_4_3_rows_27.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_28 : List (Nat × Nat) := [(9077585479745,3), (9079835756609,4), (9077585481793,3), (9079767568449,3), (9077585479712,3), (9079835758657,4), (9079837889601,81), (9079835756576,4), (10175987647521,1), (10175987648545,1), (10175989745697,1), (10179244525601,1)]

private theorem packed_4_3_check_28 :
    packed_4_3_rows_28.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_29 : List (Nat × Nat) := [(10175987647520,1), (10175987648577,2), (10175989811265,3), (10179346303041,4), (10175987648578,33), (10175989745730,2), (10179244525634,2), (10175987648576,2), (10175989811266,3), (10179346303042,4), (10175989813314,3), (10179244593218,3)]

private theorem packed_4_3_check_29 :
    packed_4_3_rows_29.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_30 : List (Nat × Nat) := [(10175989811264,3), (10179346305090,4), (10179349483586,4), (10179346303040,4), (11275499242529,1), (11275499275297,1), (11275501372449,1), (11278756152353,1), (11275499242528,1), (11275499276321,2), (11275501439009,3), (11278857930785,4)]

private theorem packed_4_3_check_30 :
    packed_4_3_rows_30.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_31 : List (Nat × Nat) := [(11275499276353,2), (11275501373505,2), (11278756153409,2), (11275499276320,2), (11275501439041,3), (11278857930817,4), (11275501441089,3), (11278756220993,3), (11275501439008,3), (11278857932865,4), (11278861111361,4), (11278857930784,4)]

private theorem packed_4_3_check_31 :
    packed_4_3_rows_31.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_32 : List (Nat × Nat) := [(9077615789089,18), (9077616837665,1), (9077618934817,1), (9079768515617,1), (9077615789088,1), (9077616870433,2), (9077619033121,3), (9079835788321,4), (9077616871457,2), (9077618968609,2), (9079768549409,2), (9077616870432,2)]

private theorem packed_4_3_check_32 :
    packed_4_3_rows_32.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_33 : List (Nat × Nat) := [(9077619034145,3), (9079835789345,4), (9077619036193,3), (9079768616993,3), (9077619033120,3), (9079835791393,4), (9079837890593,81), (9079835788320,4), (10177061356577,1), (10177061389345,1), (10177063486497,1), (10179278079009,1)]

private theorem packed_4_3_check_33 :
    packed_4_3_rows_33.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_34 : List (Nat × Nat) := [(10177061356576,1), (10177061390369,2), (10177063553057,3), (10179347351585,4), (10177061390401,2), (10177063487553,2), (10179278080065,2), (10177061390368,2), (10177063553089,3), (10179347351617,4), (10177063555137,3), (10179278147649,3)]

private theorem packed_4_3_check_34 :
    packed_4_3_rows_34.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_35 : List (Nat × Nat) := [(10177063553056,3), (10179347353665,4), (10179349516353,4), (10179347351584,4), (11276571935777,18), (11276572984353,1), (11276575081505,1), (11278789674017,1), (11276571935776,1), (11276573017121,2), (11276575179809,3), (11278858978337,4)]

private theorem packed_4_3_check_35 :
    packed_4_3_rows_35.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_36 : List (Nat × Nat) := [(11276573018145,2), (11276575115297,2), (11278789707809,2), (11276573017120,2), (11276575180833,3), (11278858979361,4), (11276575182881,3), (11278789775393,3), (11276575179808,3), (11278858981409,4), (11278861144097,4), (11278858978336,4)]

private theorem packed_4_3_check_36 :
    packed_4_3_rows_36.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_37 : List (Nat × Nat) := [(10209273644065,1), (10209273645089,1), (10209275742241,1), (10213570709537,1), (10209273644064,1), (10209273645121,2), (10209275807809,3), (10213704992833,4), (10209273645122,33), (10209275742274,2), (10213570709570,2), (10209273645120,2)]

private theorem packed_4_3_check_37 :
    packed_4_3_rows_37.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_38 : List (Nat × Nat) := [(10209275807810,3), (10213704992834,4), (10209275809858,49), (10213570777154,3), (10209275807808,3), (10213704994882,4), (10213709189186,4), (10213704992832,4), (11308785239073,1), (11308785271841,1), (11308787368993,1), (11313082336289,1)]

private theorem packed_4_3_check_38 :
    packed_4_3_rows_38.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_39 : List (Nat × Nat) := [(11308785239072,1), (11308785272865,2), (11308787435553,3), (11313216620577,4), (11308785272897,2), (11308787370049,2), (11313082337345,2), (11308785272864,2), (11308787435585,3), (11313216620609,4), (11308787437633,81), (11313082404929,3)]

private theorem packed_4_3_check_39 :
    packed_4_3_rows_39.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_40 : List (Nat × Nat) := [(11308787435552,3), (11313216622657,4), (11313220816961,4), (11313216620576,4), (11343143928865,18), (11343144977441,1), (11343147074593,1), (11347442041889,1), (11343143928864,1), (11343145010209,2), (11343147172897,3), (11347576357921,4)]

private theorem packed_4_3_check_40 :
    packed_4_3_rows_40.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

private def packed_4_3_rows_41 : List (Nat × Nat) := [(11343145011233,2), (11343147108385,2), (11347442075681,2), (11343145010208,2), (11343147173921,3), (11347576358945,4), (11343147175969,81), (11347442143265,3), (11343147172896,3), (11347576360993,4), (11347580555297,4), (11347576357920,4)]

private theorem packed_4_3_check_41 :
    packed_4_3_rows_41.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by decide +kernel

def packed_4_3_blocks : List (List (Nat × Nat)) := [
  packed_4_3_rows_0,
  packed_4_3_rows_1,
  packed_4_3_rows_2,
  packed_4_3_rows_3,
  packed_4_3_rows_4,
  packed_4_3_rows_5,
  packed_4_3_rows_6,
  packed_4_3_rows_7,
  packed_4_3_rows_8,
  packed_4_3_rows_9,
  packed_4_3_rows_10,
  packed_4_3_rows_11,
  packed_4_3_rows_12,
  packed_4_3_rows_13,
  packed_4_3_rows_14,
  packed_4_3_rows_15,
  packed_4_3_rows_16,
  packed_4_3_rows_17,
  packed_4_3_rows_18,
  packed_4_3_rows_19,
  packed_4_3_rows_20,
  packed_4_3_rows_21,
  packed_4_3_rows_22,
  packed_4_3_rows_23,
  packed_4_3_rows_24,
  packed_4_3_rows_25,
  packed_4_3_rows_26,
  packed_4_3_rows_27,
  packed_4_3_rows_28,
  packed_4_3_rows_29,
  packed_4_3_rows_30,
  packed_4_3_rows_31,
  packed_4_3_rows_32,
  packed_4_3_rows_33,
  packed_4_3_rows_34,
  packed_4_3_rows_35,
  packed_4_3_rows_36,
  packed_4_3_rows_37,
  packed_4_3_rows_38,
  packed_4_3_rows_39,
  packed_4_3_rows_40,
  packed_4_3_rows_41]

theorem packed_4_3_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_3_blocks.flatten) :
    packedCutCheck 4 139298 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139298 z.1 z.2) = true := by
    simp only [packed_4_3_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_3_check_0
    · exact packed_4_3_check_1
    · exact packed_4_3_check_2
    · exact packed_4_3_check_3
    · exact packed_4_3_check_4
    · exact packed_4_3_check_5
    · exact packed_4_3_check_6
    · exact packed_4_3_check_7
    · exact packed_4_3_check_8
    · exact packed_4_3_check_9
    · exact packed_4_3_check_10
    · exact packed_4_3_check_11
    · exact packed_4_3_check_12
    · exact packed_4_3_check_13
    · exact packed_4_3_check_14
    · exact packed_4_3_check_15
    · exact packed_4_3_check_16
    · exact packed_4_3_check_17
    · exact packed_4_3_check_18
    · exact packed_4_3_check_19
    · exact packed_4_3_check_20
    · exact packed_4_3_check_21
    · exact packed_4_3_check_22
    · exact packed_4_3_check_23
    · exact packed_4_3_check_24
    · exact packed_4_3_check_25
    · exact packed_4_3_check_26
    · exact packed_4_3_check_27
    · exact packed_4_3_check_28
    · exact packed_4_3_check_29
    · exact packed_4_3_check_30
    · exact packed_4_3_check_31
    · exact packed_4_3_check_32
    · exact packed_4_3_check_33
    · exact packed_4_3_check_34
    · exact packed_4_3_check_35
    · exact packed_4_3_check_36
    · exact packed_4_3_check_37
    · exact packed_4_3_check_38
    · exact packed_4_3_check_39
    · exact packed_4_3_check_40
    · exact packed_4_3_check_41
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_3_checked
end Erdos151.Order67.RankTwelveSupport
