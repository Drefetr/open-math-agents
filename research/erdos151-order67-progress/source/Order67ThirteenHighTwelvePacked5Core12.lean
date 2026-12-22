import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_12_rows_0 : List (Nat × Nat) := [(558484228129,5), (567074162721,6), (558618445857,5), (567208380449,5), (567212574753,6), (558618511393,5), (567208445985,5), (567212640289,5), (567212642337,6), (558618511425,5), (567208446017,5), (567212640321,5)]

private theorem packed_5_12_check_0 :
    packed_5_12_rows_0.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_1 : List (Nat × Nat) := [(567212642369,5), (567212642370,6), (558618512449,5), (567208447041,9), (567212641345,9), (567212642401,6), (567212642402,6), (558619560001,5), (567209494593,7), (567212673089,6), (567212675137,7), (567212675138,6)]

private theorem packed_5_12_check_1 :
    packed_5_12_rows_1.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_2 : List (Nat × Nat) := [(558620608545,5), (567210543137,6), (567212705825,6), (567212707873,6), (567212707905,6), (558621657121,5), (567211591713,5), (567212738593,5), (567212740641,5), (558621657153,5), (567211591745,5), (567212738625,5)]

private theorem packed_5_12_check_2 :
    packed_5_12_rows_2.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_3 : List (Nat × Nat) := [(558621659201,5), (567211593793,5), (558622806081,5), (567212740673,169), (558621657120,5), (567481176129,6), (567211591712,5), (567212776513,5), (567481211969,6), (567212738592,5), (567212740737,5), (567212776577,5)]

private theorem packed_5_12_check_3 :
    packed_5_12_rows_3.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_4 : List (Nat × Nat) := [(567481212033,6), (567212740640,5), (567212740674,5), (567212740738,5), (567212776578,5), (567481212034,6), (567212740672,5), (559692253249,5), (567242000449,6), (567246194753,7), (567246196801,7), (567246196802,6)]

private theorem packed_5_12_check_4 :
    packed_5_12_rows_4.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_5 : List (Nat × Nat) := [(560765995041,5), (567275554849,6), (567279749153,6), (567279751201,6), (567279751233,6), (561839736865,5), (567309109281,5), (567313303585,5), (567313305633,5), (561839736897,5), (567309109313,5), (567313303617,5)]

private theorem packed_5_12_check_5 :
    packed_5_12_rows_5.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_6 : List (Nat × Nat) := [(561839738945,5), (567309111361,5), (561843933249,5), (567313305665,139), (561839736864,5), (567484223553,6), (567309109280,5), (567313436737,5), (567484354625,6), (567313303584,5), (567313305729,5), (567313436801,5)]

private theorem packed_5_12_check_6 :
    packed_5_12_rows_6.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_7 : List (Nat × Nat) := [(567484354689,6), (567313305632,5), (567313305666,5), (567313305730,5), (567313436802,5), (567484354690,6), (567313305664,5), (562913413153,5), (567342598177,6), (567346792481,6), (567346858017,6), (567346858049,6)]

private theorem packed_5_12_check_7 :
    packed_5_12_rows_7.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_8 : List (Nat × Nat) := [(563987154977,5), (567376152609,5), (567380346913,5), (567380412449,5), (563987155009,5), (567376152641,5), (567380346945,5), (563987220545,5), (567376218177,5), (563991414849,5), (567380412481,123), (563987154976,5)]

private theorem packed_5_12_check_8 :
    packed_5_12_rows_8.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_9 : List (Nat × Nat) := [(567486318657,6), (567376152608,5), (567380543553,5), (567486449729,6), (567380346912,5), (567380414529,5), (567380545601,5), (567486451777,6), (567380412448,5), (567380412482,5), (567380414530,5), (567380545602,5)]

private theorem packed_5_12_check_9 :
    packed_5_12_rows_9.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_10 : List (Nat × Nat) := [(567486451778,8), (567380412480,5), (565060895777,5), (567409706017,5), (567413900321,5), (567413965857,5), (565060896801,5), (567409707041,5), (567413901345,5), (565060962337,5), (567409772577,5), (565065156641,5)]

private theorem packed_5_12_check_10 :
    packed_5_12_rows_10.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_11 : List (Nat × Nat) := [(567413966881,107), (565060895776,5), (567487367201,8), (567409706016,5), (567414097953,5), (567487498273,8), (567413900320,5), (567413968929,5), (567414100001,5), (567487500321,8), (567413965856,5), (567413966913,5)]

private theorem packed_5_12_check_11 :
    packed_5_12_rows_11.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_12 : List (Nat × Nat) := [(567413968961,5), (567414100033,5), (567487500353,6), (567413966880,5), (567447521313,5), (567447521345,5), (567447523393,5), (567447654465,5), (567488548929,6), (567447521312,5), (567212642403,12), (567212675170,10)]

private theorem packed_5_12_check_12 :
    packed_5_12_rows_12.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_13 : List (Nat × Nat) := [(567212707937,10), (567212740705,9), (567212740706,9), (567212740739,7), (567212776579,7), (567481212035,7), (567212740704,8), (567246196834,8), (567279751265,8), (567313305697,11), (567313305698,11), (567313305731,10)]

private theorem packed_5_12_check_13 :
    packed_5_12_rows_13.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_14 : List (Nat × Nat) := [(567313436803,9), (567484354691,9), (567313305696,10), (567346859073,97), (567380413505,6), (567380413506,11), (567380414562,8), (567380545634,9), (567486451810,8), (567380413504,9), (567413967905,11), (567413967937,7)]

private theorem packed_5_12_check_14 :
    packed_5_12_rows_14.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_15 : List (Nat × Nat) := [(567413968993,8), (567414100065,9), (567487500385,8), (567413967904,9), (567212676162,12), (567212708929,10), (567212741697,9), (567212741698,6), (567212741762,9), (567212776610,6), (567481212066,6), (567212741696,7)]

private theorem packed_5_12_check_15 :
    packed_5_12_rows_15.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_16 : List (Nat × Nat) := [(567246229570,6), (567279784001,97), (567313338433,6), (567313338434,6), (567313338498,11), (567313437826,9), (567484355714,6), (567313338432,7), (567346890817,7), (567380445249,11), (567380445250,10), (567380447298,11)]

private theorem packed_5_12_check_16 :
    packed_5_12_rows_16.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_17 : List (Nat × Nat) := [(567380546626,9), (567486452802,9), (567380445248,10), (567413999649,11), (567413999681,7), (567414001729,8), (567414101057,9), (567487501377,7), (567413999648,8), (567212709921,12), (567212742689,6), (567212742721,9)]

private theorem packed_5_12_check_17 :
    packed_5_12_rows_17.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_18 : List (Nat × Nat) := [(567212742785,9), (567212776641,6), (567481212097,6), (567212742688,7), (567246262337,97), (567279816737,6), (567313371169,6), (567313371201,7), (567313371265,11), (567313438849,9), (567484356737,6), (567313371168,7)]

private theorem packed_5_12_check_18 :
    packed_5_12_rows_18.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_19 : List (Nat × Nat) := [(567346923553,6), (567380477985,6), (567380478017,11), (567380480065,8), (567380547649,9), (567486453825,6), (567380477984,7), (567414031393,10), (567414032417,11), (567414034465,11), (567414102049,9), (567487502369,9)]

private theorem packed_5_12_check_19 :
    packed_5_12_rows_19.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_20 : List (Nat × Nat) := [(567414031392,10), (567212743713,81), (567212743745,5), (567212743809,5), (567212776673,5), (567481212129,6), (567212743712,5), (567212743746,82), (567212743810,5), (567212776674,5), (567481212130,6), (567212743744,5)]

private theorem packed_5_12_check_20 :
    packed_5_12_rows_20.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_21 : List (Nat × Nat) := [(567212743812,83), (567212776676,5), (567481212132,6), (567212743808,5), (567212777703,84), (567481213159,6), (567212776672,5), (567489601767,6), (567481212128,7), (567212743680,5), (567246295105,6), (567246295106,6)]

private theorem packed_5_12_check_21 :
    packed_5_12_rows_21.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_22 : List (Nat × Nat) := [(567246295170,7), (567246331010,8), (567482260610,6), (567246295104,7), (567279849505,6), (567279849537,7), (567279849601,7), (567279885441,8), (567483309185,6), (567279849504,7), (567313403937,81), (567313403969,5)]

private theorem packed_5_12_check_22 :
    packed_5_12_rows_22.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_23 : List (Nat × Nat) := [(567313404033,5), (567313439873,5), (567484357761,6), (567313403936,5), (567313403970,82), (567313404034,5), (567313439874,5), (567484357762,6), (567313403968,5), (567313404036,83), (567313439876,5), (567484357764,6)]

private theorem packed_5_12_check_23 :
    packed_5_12_rows_23.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_24 : List (Nat × Nat) := [(567313404032,5), (567313440996,84), (567484358884,6), (567313439872,5), (567489700068,6), (567484357760,7), (567313403904,5), (567346956321,6), (567346956353,7), (567346958401,8), (567346994241,8), (567485406273,6)]

private theorem packed_5_12_check_24 :
    packed_5_12_rows_24.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_25 : List (Nat × Nat) := [(567346956320,7), (567380510753,81), (567380510785,5), (567380512833,5), (567380548673,5), (567486454849,6), (567380510752,5), (567380510786,82), (567380512834,5), (567380548674,5), (567486454850,6), (567380510784,5)]

private theorem packed_5_12_check_25 :
    packed_5_12_rows_25.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_26 : List (Nat × Nat) := [(567380512898,83), (567380548738,5), (567486454914,7), (567380512832,5), (567380549858,84), (567486456034,6), (567380548672,5), (567489765602,6), (567486454848,7), (567380510720,5), (567414064161,81), (567414065185,5)]

private theorem packed_5_12_check_26 :
    packed_5_12_rows_26.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_27 : List (Nat × Nat) := [(567414067233,5), (567414103073,5), (567487503393,6), (567414064160,5), (567414065217,82), (567414067265,5), (567414103105,5), (567487503425,7), (567414065184,5), (567414067329,83), (567414103169,5), (567487503489,7)]

private theorem packed_5_12_check_27 :
    packed_5_12_rows_27.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_28 : List (Nat × Nat) := [(567414067232,5), (567414104289,84), (567487504609,6), (567414103072,5), (567489798369,6), (567487503392,7), (567414064128,5), (567247245378,12), (567280799809,8), (567314354241,11), (567314354242,6), (567314354306,6)]

private theorem packed_5_12_check_28 :
    packed_5_12_rows_28.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_29 : List (Nat × Nat) := [(567314485378,11), (567484387458,6), (567314354240,7), (567347906625,7), (567381461057,11), (567381461058,9), (567381463106,8), (567381594178,11), (567486484546,8), (567381461056,9), (567415015457,11), (567415015489,7)]

private theorem packed_5_12_check_29 :
    packed_5_12_rows_29.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_30 : List (Nat × Nat) := [(567415017537,8), (567415148609,9), (567487533121,7), (567415015456,8), (567281848353,12), (567315402785,6), (567315402817,11), (567315402881,6), (567315533953,11), (567484420225,6), (567315402784,7), (567348955169,6)]

private theorem packed_5_12_check_30 :
    packed_5_12_rows_30.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_31 : List (Nat × Nat) := [(567382509601,6), (567382509633,11), (567382511681,8), (567382642753,9), (567486517313,6), (567382509600,7), (567416063009,9), (567416064033,11), (567416066081,8), (567416197153,11), (567487565857,8), (567416063008,9)]

private theorem packed_5_12_check_31 :
    packed_5_12_rows_31.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_32 : List (Nat × Nat) := [(567316451361,81), (567316451393,5), (567316451457,5), (567316582529,5), (567484452993,6), (567316451360,5), (567316451394,82), (567316451458,5), (567316582530,5), (567484452994,6), (567316451392,5), (567316451460,83)]

private theorem packed_5_12_check_32 :
    packed_5_12_rows_32.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_33 : List (Nat × Nat) := [(567316582532,5), (567484452996,9), (567316451456,5), (567316586628,84), (567484457092,8), (567316582528,5), (567489703044,8), (567484452992,9), (567316451328,5), (567350003745,6), (567350003777,7), (567350005825,10)]

private theorem packed_5_12_check_33 :
    packed_5_12_rows_33.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_34 : List (Nat × Nat) := [(567350136897,9), (567485501505,6), (567350003744,7), (567383558177,81), (567383558209,5), (567383560257,5), (567383691329,5), (567486550081,6), (567383558176,5), (567383558210,82), (567383560258,5), (567383691330,5)]

private theorem packed_5_12_check_34 :
    packed_5_12_rows_34.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_35 : List (Nat × Nat) := [(567486550082,6), (567383558208,5), (567383560322,83), (567383691394,5), (567486550146,6), (567383560256,5), (567383695490,84), (567486554242,8), (567383691328,5), (567489768578,6), (567486550080,7), (567383558144,5)]

private theorem packed_5_12_check_35 :
    packed_5_12_rows_35.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_36 : List (Nat × Nat) := [(567417111585,81), (567417112609,5), (567417114657,5), (567417245729,5), (567487598625,6), (567417111584,5), (567417112641,82), (567417114689,5), (567417245761,5), (567487598657,7), (567417112608,5), (567417114753,83)]

private theorem packed_5_12_check_36 :
    packed_5_12_rows_36.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_37 : List (Nat × Nat) := [(567417245825,5), (567487598721,6), (567417114656,5), (567417249921,84), (567487602817,8), (567417245728,5), (567489801345,6), (567487598624,7), (567417111552,5), (567350986785,12), (567384541217,6), (567384541249,6)]

private theorem packed_5_12_check_37 :
    packed_5_12_rows_37.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_38 : List (Nat × Nat) := [(567384606785,11), (567384737857,11), (567486580801,6), (567384541216,7), (567418094625,9), (567418095649,8), (567418161185,11), (567418292257,11), (567487629345,8), (567418094624,9), (567385589793,81), (567385589825,5)]

private theorem packed_5_12_check_38 :
    packed_5_12_rows_38.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_39 : List (Nat × Nat) := [(567385655361,5), (567385786433,5), (567486613569,6), (567385589792,5), (567385589826,82), (567385655362,5), (567385786434,5), (567486613570,9), (567385589824,5), (567385657410,83), (567385788482,5), (567486615618,8)]

private theorem packed_5_12_check_39 :
    packed_5_12_rows_39.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_40 : List (Nat × Nat) := [(567385655360,5), (567385792578,84), (567486619714,8), (567385786432,5), (567489770562,8), (567486613568,9), (567385589760,5), (567419143201,81), (567419144225,5), (567419209761,5), (567419340833,5), (567487662113,6)]

private theorem packed_5_12_check_40 :
    packed_5_12_rows_40.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_41 : List (Nat × Nat) := [(567419143200,5), (567419144257,82), (567419209793,5), (567419340865,5), (567487662145,6), (567419144224,5), (567419211841,83), (567419342913,5), (567487664193,8), (567419209760,5), (567419347009,84), (567487668289,8)]

private theorem packed_5_12_check_41 :
    packed_5_12_rows_41.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_42 : List (Nat × Nat) := [(567419340832,5), (567489803329,6), (567487662112,7), (567419143168,5), (567420159009,81), (567420191777,5), (567420257313,5), (567420388385,5), (567487693857,9), (567420159008,5), (567420192801,82), (567420258337,5)]

private theorem packed_5_12_check_42 :
    packed_5_12_rows_42.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_43 : List (Nat × Nat) := [(567420389409,5), (567487694881,8), (567420191776,5), (567420260385,83), (567420391457,5), (567487696929,8), (567420257312,5), (567420395553,84), (567487701025,8), (567420388384,5), (567489804321,8), (567487693856,9)]

private theorem packed_5_12_check_43 :
    packed_5_12_rows_43.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

private def packed_5_12_rows_44 : List (Nat × Nat) := [(567420158976,5)]

private theorem packed_5_12_check_44 :
    packed_5_12_rows_44.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by decide +kernel

def packed_5_12_blocks : List (List (Nat × Nat)) := [
  packed_5_12_rows_0,
  packed_5_12_rows_1,
  packed_5_12_rows_2,
  packed_5_12_rows_3,
  packed_5_12_rows_4,
  packed_5_12_rows_5,
  packed_5_12_rows_6,
  packed_5_12_rows_7,
  packed_5_12_rows_8,
  packed_5_12_rows_9,
  packed_5_12_rows_10,
  packed_5_12_rows_11,
  packed_5_12_rows_12,
  packed_5_12_rows_13,
  packed_5_12_rows_14,
  packed_5_12_rows_15,
  packed_5_12_rows_16,
  packed_5_12_rows_17,
  packed_5_12_rows_18,
  packed_5_12_rows_19,
  packed_5_12_rows_20,
  packed_5_12_rows_21,
  packed_5_12_rows_22,
  packed_5_12_rows_23,
  packed_5_12_rows_24,
  packed_5_12_rows_25,
  packed_5_12_rows_26,
  packed_5_12_rows_27,
  packed_5_12_rows_28,
  packed_5_12_rows_29,
  packed_5_12_rows_30,
  packed_5_12_rows_31,
  packed_5_12_rows_32,
  packed_5_12_rows_33,
  packed_5_12_rows_34,
  packed_5_12_rows_35,
  packed_5_12_rows_36,
  packed_5_12_rows_37,
  packed_5_12_rows_38,
  packed_5_12_rows_39,
  packed_5_12_rows_40,
  packed_5_12_rows_41,
  packed_5_12_rows_42,
  packed_5_12_rows_43,
  packed_5_12_rows_44]

theorem packed_5_12_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_12_blocks.flatten) :
    packedCutCheck 5 16269840 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 16269840 z.1 z.2) = true := by
    simp only [packed_5_12_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_5_12_check_0
    · exact packed_5_12_check_1
    · exact packed_5_12_check_2
    · exact packed_5_12_check_3
    · exact packed_5_12_check_4
    · exact packed_5_12_check_5
    · exact packed_5_12_check_6
    · exact packed_5_12_check_7
    · exact packed_5_12_check_8
    · exact packed_5_12_check_9
    · exact packed_5_12_check_10
    · exact packed_5_12_check_11
    · exact packed_5_12_check_12
    · exact packed_5_12_check_13
    · exact packed_5_12_check_14
    · exact packed_5_12_check_15
    · exact packed_5_12_check_16
    · exact packed_5_12_check_17
    · exact packed_5_12_check_18
    · exact packed_5_12_check_19
    · exact packed_5_12_check_20
    · exact packed_5_12_check_21
    · exact packed_5_12_check_22
    · exact packed_5_12_check_23
    · exact packed_5_12_check_24
    · exact packed_5_12_check_25
    · exact packed_5_12_check_26
    · exact packed_5_12_check_27
    · exact packed_5_12_check_28
    · exact packed_5_12_check_29
    · exact packed_5_12_check_30
    · exact packed_5_12_check_31
    · exact packed_5_12_check_32
    · exact packed_5_12_check_33
    · exact packed_5_12_check_34
    · exact packed_5_12_check_35
    · exact packed_5_12_check_36
    · exact packed_5_12_check_37
    · exact packed_5_12_check_38
    · exact packed_5_12_check_39
    · exact packed_5_12_check_40
    · exact packed_5_12_check_41
    · exact packed_5_12_check_42
    · exact packed_5_12_check_43
    · exact packed_5_12_check_44
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_12_checked
end Erdos151.Order67.RankTwelveSupport
