import order67_lean.master.AcrossCheck

/-! Integer prices for H = 38 at 52 ≤ E ≤ 86. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p38_e52Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,24343191,1037481952,0,1764526085,0,146059145,[],[]⟩
 else ⟨0,0,0,10000000000000,2211485189,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,1461499265,303026820,0,1764526085,5239943422,1512450930,[],[]⟩
 else (if j < 57 then ⟨-2156488221,-10000000000000,-7772606235,359414704,854310231,0,1764526085,0,0,[],[]⟩
 else ⟨-272685672072,-10000000000000,0,0,303026820,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-10227463454,-10000000000000,-3529052171,1461499265,303026820,0,1764526085,4729952449,1512450930,[],[]⟩
 else ⟨-10000000000000,-33891192838,-48686382,11515174,1092839437,0,1764526085,0,69091046,[],[]⟩)
 else (if j < 62 then ⟨-10000000000000,-273897779352,0,0,303026820,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨-10000000000000,-58862587101,-2922998531,1461499265,303026820,0,1764526085,2750778264,1512450930,[],[]⟩
 else ⟨-1315451325,-10000000000000,-8527053063,45072279,477436548,0,1764526085,0,270433672,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-127642836036,-10000000000000,0,0,303026820,0,0,0,0,[],[]⟩
 else ⟨-12565696933,-10000000000000,-7058104342,1461499265,303026820,0,1764526085,4219961477,0,[],[]⟩)
 else (if j < 117 then ⟨-2085776955,-37642548727,-3813153504,103432214,1182239076,0,1764526085,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-256497779352,0,0,303026820,0,0,0,0,[],[]⟩
 else ⟨-10343551699,-62921040852,-6452050702,1461499265,303026820,0,1764526085,2231006438,1512450930,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨-10000000000000,-33426737709,-502665644,8636381,1076721370,0,1764526085,0,51818285,[],[]⟩
 else ⟨-10000000000000,-128854943316,0,0,303026820,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨-10000000000000,-58256533461,-5845997062,1461499265,303026820,0,1764526085,404182393,1512450930,[],[]⟩
 else (if j < 169 then ⟨-14190199293,-10000000000000,-27813414780,1372282876,392243210,0,1764526085,0,0,[],[]⟩
 else ⟨-79295224024,-10000000000000,0,0,303026820,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-12524671876,-10000000000000,-10587156513,1164091949,303026820,0,1764526085,141082701,0,[],[]⟩
 else ⟨-2551353859,-40379309023,-5217276714,0,1275676930,0,1764526085,0,0,[],[]⟩)
 else (if j < 174 then ⟨-989791054,-237118197244,0,0,303026820,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-11279305260,-64096022223,-9981102873,1286189276,303026820,0,1764526085,0,0,[(8,47838051)],[]⟩
 else ⟨-1716597025,-37028339454,-4286489410,91707967,1134745487,0,1764526085,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-120154943316,0,0,303026820,0,0,0,0,[],[]⟩
 else ⟨-9819632309,-61041639911,-9375049233,1381498311,303026820,0,1764526085,0,1432449976,[(9,136439003)],[]⟩)
 else (if j < 181 then ⟨-10000000000000,-32962282580,-956644906,5757587,1060603304,0,1764526085,0,34545523,[],[]⟩
 else (if j < 182 then ⟨-10000000000000,-80507331304,0,0,303026820,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-57650479821,-8768995593,1461499265,303026820,0,1764526085,0,1512450930,[(7,277487640)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-16885298331,-10000000000000,-31546207096,1416891071,347635015,0,1764526085,0,0,[],[]⟩
 else ⟨-55121418018,-10000000000000,0,0,303026820,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-17242163890,-10000000000000,-14116208683,1461499265,303026820,0,1764526085,58797685578,0,[(6,9266284341)],[]⟩
 else (if j < 229 then ⟨-13841934559,-68736273503,-27308761342,1314238753,450287332,0,1764526085,0,0,[],[]⟩
 else ⟨-3417240922,-211446056585,0,11152049,303026820,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-12917069076,-65603851375,-13510155044,1198630568,303026820,0,1764526085,0,0,[(8,242924985)],[]⟩
 else ⟨-2565905466,-40422963842,-5612226021,0,1282952733,0,1764526085,0,0,[],[]⟩)
 else (if j < 234 then ⟨-1708620461,-109746322855,0,0,303026820,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-11617278042,-64706204701,-12904101404,1313924843,303026820,0,1764526085,0,1364876508,[(6,424803936)],[]⟩
 else ⟨-1695661701,-36622051168,-4135513188,57359736,1175457979,0,1764526085,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-74707331304,0,0,303026820,0,0,0,0,[],[]⟩
 else ⟨-10098208416,-61488481533,-12298047764,1401809294,303026820,0,1764526085,0,1452760959,[(9,373485205)],[]⟩)
 else (if j < 241 then ⟨-10000000000000,-32733152360,-2755699205,40706395,821699282,0,1764526085,0,0,[],[]⟩
 else (if j < 242 then ⟨-10000000000000,-56333525298,0,0,303026820,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-57650479821,-11691994124,1461499265,303026820,0,1764526085,0,906397290,[(6,714834892)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-19580397369,-10000000000000,-35278999413,1461499265,303026820,0,1764526085,0,1512450930,[],[]⟩
 else ⟨-40617134414,-10000000000000,0,0,303026820,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-12359906243,-60441959673,-22038532450,662659056,1101867030,0,1764526085,0,1512450930,[(8,266998134)],[]⟩
 else (if j < 288 then ⟨-5844690791,-180919016190,0,4787789,303026820,0,0,0,0,[],[]⟩
 else ⟨-6393539383,-47108030366,-11216157884,192329956,1213724934,0,1764526085,0,1153979735,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-4136070329,-96550837822,0,0,303026820,0,0,0,0,[],[]⟩
 else ⟨-2427449868,-40007597050,-6313189736,0,1213724934,0,1764526085,0,0,[],[]⟩)
 else (if j < 294 then ⟨-2427449868,-67289031392,0,0,303026820,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-12242459448,-66106210892,-15827099935,1377561488,303026820,0,1764526085,10000000000000,1428513153,[(5,2000856825977)],[]⟩
 else ⟨-1464530669,-36145697647,-4825319796,58044122,1111072617,0,1764526085,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-1464530669,-51617392631,0,0,303026820,0,0,0,0,[],[]⟩
 else ⟨-11691994124,-62921040852,-15221046295,1461499265,303026820,0,1764526085,10000000000000,1512450930,[(5,2000974460622)],[]⟩)
 else (if j < 301 then ⟨-10000000000000,-32033372323,-1864603431,0,1028367171,0,1764526085,0,0,[],[]⟩
 else (if j < 302 then ⟨-10000000000000,-41829241694,0,0,303026820,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-57650479821,-14614992655,1461499265,303026820,0,1764526085,10000000000000,1512450930,[(5,2001327121044)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨10146030608,-10000000000000,-31719287728,1450458750,314067335,0,1764526085,0,0,[],[]⟩
 else ⟨-3941177660,-10000000000000,0,252075155,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨13898544734,-32775132887,-14823753966,632432637,1132093448,303026820,1764526085,0,0,[],[]⟩
 else (if j < 344 then ⟨16941404592,-137444663638,0,252075155,0,303026820,0,0,0,[],[]⟩
 else ⟨18174275025,-23769636252,-7990491465,334381782,1297504339,303026820,1764526085,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨18998138935,-64971151849,0,252075155,0,303026820,0,0,0,[],[]⟩
 else ⟨21549883713,-17487590363,-3665287605,190198851,1297504339,303026820,1764526085,0,0,[],[]⟩)
 else (if j < 352 then ⟨21054873277,-39442158357,0,252075155,0,303026820,0,0,0,[],[]⟩
 else (if j < 353 then ⟨24317718541,-12133552545,-292118290,101311290,1225381816,303026820,1764526085,0,0,[],[]⟩
 else ⟨23111607620,-25649294440,0,252075155,0,303026820,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨25931593004,-10191353224,1782845613,156668775,1261443078,303026820,2161195728,0,0,[],[]⟩
 else ⟨25168341963,-16550882352,0,252075155,0,303026820,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨-10000000000000,-8961459874,3857809516,212026260,1297504339,303026820,1764526085,0,0,[],[]⟩
 else (if j < 392 then ⟨-10000000000000,-9799696180,0,252075155,0,303026820,0,0,0,[],[]⟩
 else ⟨7979913440,-10000000000000,-36158692506,1464131603,0,0,3796589401,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-60055877753,-10000000000000,0,9968605502,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨11396852025,-45977115201,-29641697415,1294106073,470420012,0,1764526085,0,0,[],[]⟩
 else ⟨19733099368,-130695465894,0,252075155,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨19124098652,-26052739323,-12270439283,364970663,1266915458,110160687,1764526085,0,0,[],[]⟩
 else (if j < 404 then ⟨21789833711,-60623019120,0,252075155,0,0,0,0,0,[],[]⟩
 else ⟨18119364542,-23041227090,-8536899507,334381782,1266915458,303026820,1764526085,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨18998138935,-39530702473,0,252075155,0,303026820,0,0,0,[],[]⟩
 else ⟨21360317851,-17129483492,-4413678716,207030773,1266915458,303026820,1764526085,0,0,[],[]⟩)
 else (if j < 412 then ⟨21054873277,-26744069698,0,252075155,0,303026820,0,0,0,[],[]⟩
 else (if j < 413 then ⟨23787654974,-13151308284,-1345131592,167569236,1266915458,303026820,3019052568,0,0,[],[]⟩
 else ⟨23111607620,-18249396296,0,252075155,0,303026820,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨25449609713,-10516231583,328757345,216916686,1184677875,303026820,3024244998,0,0,[],[]⟩
 else ⟨-5221053150,-6835803395,0,252075155,0,303026820,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨-10000000000000,-9500904564,792241698,288201330,1184677875,303026820,2120025062,0,0,[(2,76580597)],[]⟩
 else (if j < 452 then ⟨-10000000000000,-6778282971,0,252075155,0,303026820,0,0,0,[],[]⟩
 else ⟨8405485670,-50584004979,-34530022637,1410935074,353591011,0,5369874101,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨17676365026,-124681228584,0,252075155,0,0,0,0,0,[],[]⟩
 else ⟨18585224261,-28666664175,-16219565320,395559544,1236326578,0,4433500147,0,0,[],[]⟩)
 else (if j < 460 then ⟨19733099368,-59672634808,0,252075155,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨20886669648,-24883687411,-13257490074,364970663,1236326578,0,1764526085,0,0,[],[]⟩
 else ⟨21789833711,-36631947320,0,252075155,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨23188115036,-21100710648,-10295414829,334381782,1236326578,0,2663890330,0,0,[],[]⟩
 else ⟨23846568054,-24083236405,0,252075155,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨21280572956,-16551734687,-5381711761,223862695,1181416094,303026820,3059904747,0,0,[],[]⟩
 else (if j < 472 then ⟨21054873277,-19125216503,0,252075155,0,303026820,0,0,0,[],[]⟩
 else ⟨23365233182,-13645664699,-3200294826,212026260,1297504339,303026820,3621323076,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨23111607620,-13316130867,0,252075155,0,303026820,0,0,0,[],[]⟩
 else ⟨24879332564,-11418954456,-2736810473,288201330,1184677875,303026820,3174496672,0,0,[(2,76580597)],[]⟩)
 else (if j < 480 then ⟨12964946523,-6835803395,0,252075155,0,303026820,0,0,0,[],[]⟩
 else (if j < 481 then ⟨-10000000000000,-8159741594,-1988187546,216916686,1265268206,303026820,2359669551,0,0,[(2,121683004)],[]⟩
 else ⟨-10000000000000,-857133317,0,0,252075155,303026820,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨-22676221584,-142414762699,0,5296148481,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 520 then ⟨21749700609,-32469305608,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨23806434952,-21485471982,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 528 then ⟨25863169295,-14072478070,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨27919903637,-8444904014,0,0,0,0,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨17945806543,-5075460402,0,0,0,303026820,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 540 then ⟨17538887824,-2298450604,0,0,0,303026820,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨-10000000000000,-228980476,0,0,0,303026820,0,0,0,[],[]⟩
 else ⟨-66784792914,-274740476689,0,10809719898,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 580 then ⟨9138626170,-50403280998,0,1576384305,0,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨19748401788,-22387345572,0,507254145,0,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 588 then ⟨24685190151,-9568807237,0,0,0,73623696,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨25134587007,-6895351812,0,0,862357599,174082289,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨24225597147,-6627777565,0,112826464,846198482,303026820,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 600 then ⟨25282956644,-2298450604,0,0,846198482,303026820,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨-10000000000000,0,0,0,846198482,303026820,0,0,0,[],[]⟩
 else ⟨18011868229,-33632982776,0,865551876,0,0,0,0,0,[],[⟨1,2,122,531097105⟩]⟩)
 else (if j < 641 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 644 then ⟨27842917291,-12684248336,0,12520822,0,0,0,0,0,[],[⟨1,2,122,923424801⟩]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨27618823475,-6936045024,0,0,0,0,0,0,0,[],[⟨1,2,122,583654050⟩]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 652 then ⟨31332775622,-4124388390,0,0,0,0,0,0,0,[],[⟨1,2,122,687398065⟩]⟩
 else (if j < 653 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨27280914194,-2364979148,0,0,0,217234542,0,0,0,[],[⟨1,2,122,635194026⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨20544379037,-2140378613,0,0,0,303026820,0,0,0,[],[⟨2,1,286,428724144⟩]⟩)
 else (if j < 661 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 701 then ⟨-10000000000000,-1125014464,0,0,0,303026820,0,0,0,[],[⟨2,1,286,516850446⟩]⟩
 else ⟨25031564000,-13160193623,0,11836435,0,0,0,0,0,[],[⟨1,2,156,151367896⟩,⟨1,1,162,853890537⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨26986898869,-12041643589,0,0,0,0,0,0,0,[],[⟨1,2,156,219194760⟩,⟨1,1,162,1215392384⟩]⟩
 else ⟨27719509426,-10302362175,0,0,0,0,0,0,0,[],[⟨1,1,162,1717060363⟩]⟩)
 else (if j < 717 then ⟨21334873693,-6671348639,0,0,0,303026820,0,0,0,[],[⟨1,1,162,1251983875⟩]⟩
 else (if j < 721 then ⟨23033327294,-4103509831,0,0,1364455210,123208434,0,0,0,[],[]⟩
 else ⟨-10000000000000,-1985772553,0,0,794219749,303026820,0,0,0,[],[⟨1,2,156,224106123⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨21986723196,-17170603625,0,0,0,0,0,0,0,[],[⟨1,2,186,1717060363⟩]⟩
 else (if j < 769 then ⟨22233198399,-15534375084,0,0,0,0,0,0,0,[],[⟨1,2,186,1896849581⟩]⟩
 else ⟨23002112957,-12111874356,0,0,0,0,0,0,0,[],[⟨1,2,186,1815419122⟩]⟩))
 else (if j < 777 then ⟨23729349223,-9260390177,0,0,0,0,0,0,0,[],[⟨1,2,186,1754827809⟩]⟩
 else (if j < 781 then ⟨18026697157,-3852791113,0,0,0,0,0,0,0,[],[⟨1,2,186,1368570733⟩]⟩
 else ⟨-10000000000000,-1570811928,0,0,0,148243070,0,0,0,[],[⟨1,2,186,1030162731⟩]⟩))))))))

def p38_e52 : Book := ⟨38,true,false,-123509713171,-336145748708,7623336215,14943750000,40106250000,2821203414020,303026820,252075155,⟨87,12,16,1,0,2,0,0⟩,p38_e52Rates⟩
def p38_e52Root : AcrossRates := ⟨0,0,-18815705175,18815705175,0,0,1,86⟩

theorem p38_e52_upper : weightedUpper p38_e52 = -2807572395 := by decide +kernel

theorem p38_e52_private : PrivOK p38_e52 := by
  have a : groups.all (fun p => (p38_e52.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p38_e52Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p38_e52Test0 : p38_e52Keys0.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p38_e52Test2 : p38_e52Keys2.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p38_e52Test4 : p38_e52Keys4.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p38_e52Test6 : p38_e52Keys6.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p38_e52Test8 : p38_e52Keys8.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p38_e52Test10 : p38_e52Keys10.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p38_e52Test12 : p38_e52Keys12.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p38_e52Test14 : p38_e52Keys14.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p38_e52Test16 : p38_e52Keys16.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p38_e52Test18 : p38_e52Keys18.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p38_e52Test20 : p38_e52Keys20.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p38_e52Test22 : p38_e52Keys22.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p38_e52Test24 : p38_e52Keys24.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p38_e52Test26 : p38_e52Keys26.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p38_e52Test28 : p38_e52Keys28.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p38_e52Test30 : p38_e52Keys30.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p38_e52Test32 : p38_e52Keys32.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p38_e52Test34 : p38_e52Keys34.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p38_e52Test36 : p38_e52Keys36.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p38_e52Test38 : p38_e52Keys38.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p38_e52Test40 : p38_e52Keys40.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p38_e52Test42 : p38_e52Keys42.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p38_e52Test44 : p38_e52Keys44.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p38_e52Test46 : p38_e52Keys46.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p38_e52Test48 : p38_e52Keys48.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p38_e52Test50 : p38_e52Keys50.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p38_e52Test52 : p38_e52Keys52.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p38_e52Test54 : p38_e52Keys54.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p38_e52Test56 : p38_e52Keys56.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p38_e52Test58 : p38_e52Keys58.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p38_e52Test60 : p38_e52Keys60.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p38_e52Test62 : p38_e52Keys62.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p38_e52Test64 : p38_e52Keys64.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p38_e52Test66 : p38_e52Keys66.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p38_e52Test68 : p38_e52Keys68.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p38_e52Test70 : p38_e52Keys70.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p38_e52Test72 : p38_e52Keys72.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p38_e52Test74 : p38_e52Keys74.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p38_e52Test76 : p38_e52Keys76.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p38_e52Test78 : p38_e52Keys78.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p38_e52Test80 : p38_e52Keys80.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p38_e52Test82 : p38_e52Keys82.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p38_e52Test84 : p38_e52Keys84.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p38_e52Test86 : p38_e52Keys86.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p38_e52Test88 : p38_e52Keys88.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p38_e52Test90 : p38_e52Keys90.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p38_e52Test92 : p38_e52Keys92.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p38_e52Test94 : p38_e52Keys94.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p38_e52Test96 : p38_e52Keys96.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p38_e52Test98 : p38_e52Keys98.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p38_e52Test100 : p38_e52Keys100.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p38_e52Test102 : p38_e52Keys102.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p38_e52Test104 : p38_e52Keys104.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p38_e52Test106 : p38_e52Keys106.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p38_e52Test108 : p38_e52Keys108.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p38_e52Test110 : p38_e52Keys110.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p38_e52Test112 : p38_e52Keys112.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p38_e52Test114 : p38_e52Keys114.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p38_e52Test116 : p38_e52Keys116.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p38_e52Test118 : p38_e52Keys118.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p38_e52Test120 : p38_e52Keys120.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p38_e52Test122 : p38_e52Keys122.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p38_e52Test124 : p38_e52Keys124.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p38_e52Test126 : p38_e52Keys126.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p38_e52Test128 : p38_e52Keys128.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p38_e52Test130 : p38_e52Keys130.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p38_e52Test132 : p38_e52Keys132.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p38_e52Test134 : p38_e52Keys134.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p38_e52Test136 : p38_e52Keys136.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p38_e52Test138 : p38_e52Keys138.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p38_e52Test140 : p38_e52Keys140.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p38_e52Test142 : p38_e52Keys142.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p38_e52Test144 : p38_e52Keys144.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p38_e52Test146 : p38_e52Keys146.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p38_e52Test148 : p38_e52Keys148.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p38_e52Test150 : p38_e52Keys150.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p38_e52Test152 : p38_e52Keys152.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p38_e52Test154 : p38_e52Keys154.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p38_e52Test156 : p38_e52Keys156.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p38_e52Test158 : p38_e52Keys158.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel
private def p38_e52Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p38_e52Test160 : p38_e52Keys160.all (acrossTest p38_e52 p38_e52Root) = true := by decide +kernel

theorem p38_e52_checked : AcrossChecked p38_e52 p38_e52Root := by
  apply across_of_test
  rw [show groups = p38_e52Keys0 ++ p38_e52Keys2 ++ p38_e52Keys4 ++ p38_e52Keys6 ++ p38_e52Keys8 ++ p38_e52Keys10 ++ p38_e52Keys12 ++ p38_e52Keys14 ++ p38_e52Keys16 ++ p38_e52Keys18 ++ p38_e52Keys20 ++ p38_e52Keys22 ++ p38_e52Keys24 ++ p38_e52Keys26 ++ p38_e52Keys28 ++ p38_e52Keys30 ++ p38_e52Keys32 ++ p38_e52Keys34 ++ p38_e52Keys36 ++ p38_e52Keys38 ++ p38_e52Keys40 ++ p38_e52Keys42 ++ p38_e52Keys44 ++ p38_e52Keys46 ++ p38_e52Keys48 ++ p38_e52Keys50 ++ p38_e52Keys52 ++ p38_e52Keys54 ++ p38_e52Keys56 ++ p38_e52Keys58 ++ p38_e52Keys60 ++ p38_e52Keys62 ++ p38_e52Keys64 ++ p38_e52Keys66 ++ p38_e52Keys68 ++ p38_e52Keys70 ++ p38_e52Keys72 ++ p38_e52Keys74 ++ p38_e52Keys76 ++ p38_e52Keys78 ++ p38_e52Keys80 ++ p38_e52Keys82 ++ p38_e52Keys84 ++ p38_e52Keys86 ++ p38_e52Keys88 ++ p38_e52Keys90 ++ p38_e52Keys92 ++ p38_e52Keys94 ++ p38_e52Keys96 ++ p38_e52Keys98 ++ p38_e52Keys100 ++ p38_e52Keys102 ++ p38_e52Keys104 ++ p38_e52Keys106 ++ p38_e52Keys108 ++ p38_e52Keys110 ++ p38_e52Keys112 ++ p38_e52Keys114 ++ p38_e52Keys116 ++ p38_e52Keys118 ++ p38_e52Keys120 ++ p38_e52Keys122 ++ p38_e52Keys124 ++ p38_e52Keys126 ++ p38_e52Keys128 ++ p38_e52Keys130 ++ p38_e52Keys132 ++ p38_e52Keys134 ++ p38_e52Keys136 ++ p38_e52Keys138 ++ p38_e52Keys140 ++ p38_e52Keys142 ++ p38_e52Keys144 ++ p38_e52Keys146 ++ p38_e52Keys148 ++ p38_e52Keys150 ++ p38_e52Keys152 ++ p38_e52Keys154 ++ p38_e52Keys156 ++ p38_e52Keys158 ++ p38_e52Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p38_e52Test0, p38_e52Test2, p38_e52Test4, p38_e52Test6, p38_e52Test8, p38_e52Test10, p38_e52Test12, p38_e52Test14, p38_e52Test16, p38_e52Test18, p38_e52Test20, p38_e52Test22, p38_e52Test24, p38_e52Test26, p38_e52Test28, p38_e52Test30, p38_e52Test32, p38_e52Test34, p38_e52Test36, p38_e52Test38, p38_e52Test40, p38_e52Test42, p38_e52Test44, p38_e52Test46, p38_e52Test48, p38_e52Test50, p38_e52Test52, p38_e52Test54, p38_e52Test56, p38_e52Test58, p38_e52Test60, p38_e52Test62, p38_e52Test64, p38_e52Test66, p38_e52Test68, p38_e52Test70, p38_e52Test72, p38_e52Test74, p38_e52Test76, p38_e52Test78, p38_e52Test80, p38_e52Test82, p38_e52Test84, p38_e52Test86, p38_e52Test88, p38_e52Test90, p38_e52Test92, p38_e52Test94, p38_e52Test96, p38_e52Test98, p38_e52Test100, p38_e52Test102, p38_e52Test104, p38_e52Test106, p38_e52Test108, p38_e52Test110, p38_e52Test112, p38_e52Test114, p38_e52Test116, p38_e52Test118, p38_e52Test120, p38_e52Test122, p38_e52Test124, p38_e52Test126, p38_e52Test128, p38_e52Test130, p38_e52Test132, p38_e52Test134, p38_e52Test136, p38_e52Test138, p38_e52Test140, p38_e52Test142, p38_e52Test144, p38_e52Test146, p38_e52Test148, p38_e52Test150, p38_e52Test152, p38_e52Test154, p38_e52Test156, p38_e52Test158, p38_e52Test160]

end Erdos151.Order67.Master
