import order67_lean.master.SevenCheck

/-! Integer prices for H = 35 at 44 ≤ E ≤ 48. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p35_e44Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-1074483352,0,403431133,0,1250249996,0,0,[],[]⟩
 else ⟨0,0,0,0,4088849266,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,656134124,403431133,0,1059565257,1929091226,908198791,[(10,190684739)],[]⟩
 else (if j < 57 then ⟨0,0,-1955353271,0,808338651,0,1250249996,0,0,[],[]⟩
 else ⟨-473363061886,0,0,0,403431133,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-5249072990,0,-2119130513,656134124,403431133,0,1250249996,403613314,0,[],[]⟩
 else ⟨0,-58546122072,-1128298345,0,403431133,0,1250249996,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-476822462789,0,0,403431133,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-66966736532,-1312268248,631830076,403431133,0,1059565257,258263123,883894744,[(9,190684739)],[]⟩
 else ⟨-2906058427,0,-5025188941,98365989,961199267,0,1250249996,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-215383792596,0,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨-7368203503,0,-4238261027,656134124,403431133,0,1059565257,2501145443,0,[(9,190684739)],[]⟩)
 else (if j < 117 then ⟨0,-61059825240,-1955353271,0,821792399,0,1250249996,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-435591584814,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨-21170461519,-72810185132,-3431398761,656134124,403431133,0,1168441842,0,0,[(9,81808154)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-57842415087,-1182113337,0,403431133,0,1250249996,0,0,[],[]⟩
 else ⟨0,-220258332912,0,0,403431133,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-66402914741,-2624536495,643982100,403431133,0,1071335307,0,896046768,[(8,303457237)],[]⟩
 else (if j < 169 then ⟨-4525274320,0,-6644404834,35876662,1023688595,0,1230428093,0,215259970,[(6,19821903)],[]⟩
 else ⟨-129385659155,0,0,0,403431133,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-6014459698,0,-6357391540,222024834,403431133,0,1059565257,0,0,[(11,190684739)],[]⟩
 else ⟨-2852629708,-69383461077,-4971760221,91687399,967877857,0,1250249996,0,0,[],[]⟩)
 else (if j < 174 then ⟨-2119130513,-390122445812,0,0,403431133,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-7368203503,-77992336998,-5550529274,656134124,403431133,0,1697810213,0,0,[(11,32263992)],[]⟩
 else ⟨0,-60517486278,-1955353271,0,835246147,0,1250249996,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-200325193284,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨-4436985585,-70373922917,-4743667008,554623198,403431133,0,1059565257,0,806687866,[(7,471044721)],[]⟩)
 else (if j < 181 then ⟨0,-57138708101,-1235928330,0,403431133,0,1250249996,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-135680382562,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨0,-65839092949,-3936804743,656134124,403431133,0,1059565257,0,908198791,[(7,485345181)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-6357391540,0,-8538050810,0,1038039260,0,1250249996,0,0,[],[]⟩
 else ⟨-86334666694,0,0,0,403431133,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-7086009712,0,-8476522054,91077272,403431133,0,1059565257,0,0,[(6,992065992)],[]⟩
 else (if j < 229 then ⟨-4453520997,-72949782350,-6572651510,26907496,1032657760,0,1235042246,0,161444978,[(9,15207750)],[]⟩
 else ⟨-4238261027,-340415045784,0,0,403431133,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-9487334017,-134883638422,-7669659788,656134124,403431133,0,1059565257,2123997698,0,[(11,190684739)],[]⟩
 else ⟨-2119130513,-67193591884,-4011699626,0,946284556,0,1250249996,0,0,[],[]⟩)
 else (if j < 234 then ⟨-2119130513,-178272923144,0,0,403431133,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-7368203503,-77992336998,-6862797522,656134124,403431133,0,1668055756,0,0,[],[]⟩
 else ⟨0,-60625116263,-1955353271,0,848699896,0,1250249996,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-122846489050,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨-4744530322,-71296557127,-6055935256,593066290,403431133,0,1059565257,0,845130958,[(6,649832743)],[]⟩)
 else (if j < 241 then ⟨0,-56435001116,-455822132,0,611911431,0,1250249996,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-94098977094,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨0,-65817027936,-5249072990,655131169,403431133,0,1059565257,0,907195836,[(6,758557390)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-9687453776,0,-13374310258,151366465,908198791,0,1250249996,0,908198791,[],[]⟩
 else ⟨-60504071217,0,0,0,403431133,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-6357391540,-76072844203,-8570339806,0,1043420759,0,1250249996,0,0,[],[]⟩
 else (if j < 288 then ⟨-6357391540,-286281960397,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨-4536575751,-73074364481,-6655706264,37289341,1022275916,0,1250249996,0,223736043,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-4238261027,-154101522489,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨-2119130513,-67594441910,-4111912133,0,996390810,0,1200885490,0,0,[(5,49364505)],[]⟩)
 else (if j < 294 then ⟨-2119130513,-108599841863,0,0,403431133,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-7368203503,-77992336998,-8175065769,656134124,403431133,0,1529999053,0,0,[],[]⟩
 else ⟨0,-62312039152,-2119130513,0,1059565257,0,1059565257,0,0,[(5,190684739)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-84814706640,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨-5249072990,-72810185132,-7368203503,656134124,403431133,0,1059565257,0,908198791,[(10,190684739)],[]⟩)
 else (if j < 301 then ⟨0,-55731294131,0,0,977676635,0,1059565257,0,0,[(5,190684739)],[]⟩
 else (if j < 302 then ⟨0,-69716189578,0,0,403431133,0,0,0,0,[],[]⟩
 else ⟨0,-65839092949,-6561341238,656134124,403431133,0,1059565257,0,908198791,[(10,190684739)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨36522202045,0,-12606197260,372178451,786798760,403431133,1196709826,0,0,[(7,53540170)],[]⟩
 else ⟨-126584451,0,0,151366465,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨38218549069,-31515435021,-10865025822,404554231,800059372,403431133,1063080093,0,0,[(3,187169903)],[]⟩
 else (if j < 344 then ⟨46698949326,-252818191207,0,151366465,0,0,0,0,0,[],[]⟩
 else ⟨40295197093,-27847272259,-9233430360,436930012,813319983,379662320,1059565257,0,0,[(4,190684739)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨42199404469,-123691319239,0,151366465,0,403431133,0,0,0,[],[]⟩
 else ⟨43185102580,-20512319780,-5634510568,272573360,977676635,403431133,1059565257,0,0,[(3,190684739)],[]⟩)
 else (if j < 352 then ⟨44154757740,-73717951612,0,151366465,0,403431133,0,0,0,[],[]⟩
 else (if j < 353 then ⟨45795564821,-15244296796,-2860271084,190684739,1059565257,403431133,1678217222,0,0,[],[]⟩
 else ⟨46110111011,-47753591162,0,151366465,0,403431133,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨48863774881,-9417359529,465998902,51577640,1151531014,403431133,1509448827,0,0,[],[]⟩
 else ⟨48065464282,-31392833584,0,151366465,0,403431133,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5917110824,2688207884,26907496,1223342499,403431133,1059565257,0,0,[(2,671040466)],[]⟩
 else (if j < 392 then ⟨0,-19833877442,0,151366465,0,403431133,0,0,0,[],[]⟩
 else ⟨41021746902,0,-16344481775,372178451,787088465,0,3946322767,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨9701484931,0,0,151366465,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨43451366390,-31891753602,-12950036887,312895173,846178605,0,2800060037,0,0,[],[]⟩
 else ⟨44743596055,-220479718409,0,151366465,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨37964178097,-31463453012,-11182989537,436350603,813899393,403431133,2224108854,0,0,[(2,158651380)],[]⟩
 else (if j < 404 then ⟨46698949326,-102771253343,0,151366465,0,0,0,0,0,[],[]⟩
 else ⟨40525760888,-25964540999,-8638666224,377453599,872796397,394990290,1881388847,0,0,[(3,375826866)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨42199404469,-68201691888,0,151366465,0,403431133,0,0,0,[],[]⟩
 else ⟨45365689462,-14655630382,-3382170363,0,1214373334,403431133,1967246115,0,0,[],[]⟩)
 else (if j < 412 then ⟨44154757740,-44947857859,0,151366465,0,403431133,0,0,0,[],[]⟩
 else (if j < 413 then ⟨47251623330,-11488857371,-1423609607,8677425,1232457535,403431133,1694029819,0,0,[],[]⟩
 else ⟨46110111011,-30213416133,0,151366465,0,403431133,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨48863774881,-8664312255,439091406,51577640,1164984762,403431133,1441160643,0,0,[(2,63545558),(5,243581040)],[]⟩
 else ⟨48065464282,-19738670558,0,151366465,0,403431133,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5940214439,2095375112,86190773,1164059222,403431133,1059565257,0,0,[(5,190684739)],[]⟩
 else (if j < 452 then ⟨0,-11698037071,0,151366465,0,403431133,0,0,0,[],[]⟩
 else ⟨41921533989,-34673251655,-14598336320,259705065,990544931,0,3655378391,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨42788242784,-184230539070,0,151366465,0,0,0,0,0,[],[]⟩
 else ⟨44678307834,-28100734204,-10905375872,159527493,999642854,0,1899945601,0,0,[(3,118597718)],[]⟩)
 else (if j < 460 then ⟨44743596055,-87284316304,0,151366465,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨46667762871,-21499084905,-7692184713,0,1250249996,77632386,1386857135,0,0,[],[]⟩
 else ⟨46698949326,-53699033664,0,151366465,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨43410336191,-18397277328,-5644807523,0,1250249996,403431133,1583645675,0,0,[],[]⟩
 else ⟨42199404469,-40795159651,0,151366465,0,403431133,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨45365689462,-13992274763,-3597430333,0,1250249996,403431133,1764160145,0,0,[],[]⟩
 else (if j < 472 then ⟨44154757740,-28251857373,0,151366465,0,403431133,0,0,0,[],[]⟩
 else ⟨47107327855,-11004728560,-1547349232,26714360,1222956226,403431133,1515567168,0,0,[(2,473568514)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨46110111011,-18991679251,0,151366465,0,403431133,0,0,0,[],[]⟩
 else ⟨48438768273,-7778567031,-23755401,36456071,1213504220,403431133,1243567783,0,0,[(2,477928117)],[]⟩)
 else (if j < 480 then ⟨47979126697,-11806260003,0,151366465,0,403431133,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-4787721225,783106865,53814993,1196435003,403431133,1059565257,0,0,[(2,825419082)],[]⟩
 else ⟨0,-3982177597,0,0,151366465,403431133,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-26095192014,-15134324212,0,0,0,1250249996,0,0,[],[]⟩
 else ⟨-12380336000,-189197965031,0,7047438813,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-22356977070,-12687639213,0,0,0,1250249996,0,0,[],[]⟩
 else (if j < 520 then ⟨45954527777,-43125284112,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-18618762127,-10240954214,0,0,0,1250249996,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨47909881048,-29039767276,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-15372082457,-7794269215,0,0,0,1250249996,0,0,[],[]⟩)
 else (if j < 528 then ⟨43410336191,-23699471020,0,0,0,403431133,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-12125402787,-5347584217,0,0,0,1250249996,0,0,[],[]⟩
 else ⟨45365689462,-15927872402,0,0,0,403431133,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-8824159292,-2986508197,0,0,0,1250249996,0,0,[],[]⟩
 else ⟨46368245854,-9508090998,0,0,0,403431133,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5799607638,-1336023649,0,0,0,1250249996,0,0,[],[]⟩
 else (if j < 540 then ⟨39149813404,-3414992242,0,0,0,403431133,0,0,0,[],[]⟩
 else ⟨0,-2947437532,-529161383,0,0,0,1250249996,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-280011532,0,0,0,403431133,0,0,0,[],[]⟩
 else ⟨-28942517228,-238884508715,0,9117711467,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-21550114804,-12741454205,0,0,0,1250249996,0,0,[],[]⟩
 else (if j < 580 then ⟨37828156835,-41477048096,0,1015796368,0,0,0,0,0,[],[]⟩
 else ⟨0,-17811899861,-10294769207,0,0,0,1250249996,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨47909881048,-15391313063,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-14565220191,-7848084208,0,0,0,1250249996,0,0,[],[]⟩)
 else (if j < 588 then ⟨46041246544,-12144633393,0,0,0,238999236,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-11318540521,-5487008189,0,0,0,1250249996,0,0,[],[]⟩
 else ⟨46179337657,-8897953724,0,0,581627505,311780827,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-8017297026,-3455154162,0,0,0,1250249996,0,0,[],[]⟩
 else ⟨45029698178,-7092841354,0,30873905,1100883230,403431133,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-4992745373,-2648291896,0,0,0,1250249996,0,0,[],[]⟩
 else (if j < 600 then ⟨46628382912,-3186377679,0,0,1223174049,370014790,0,0,0,[],[]⟩
 else ⟨0,-2140575266,-1841429631,0,0,0,1250249996,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-452393079,0,0,1108844694,403431133,0,0,0,[],[]⟩
 else ⟨53947118389,-22206368216,0,10381844,0,0,0,0,0,[],[⟨1,2,122,1345940894⟩]⟩)
 else (if j < 641 then ⟨0,-17005037595,-10348584199,0,0,0,1250249996,0,0,[],[]⟩
 else (if j < 644 then ⟨56030125695,-16222407346,0,0,0,0,0,0,0,[],[⟨1,2,122,1353374108⟩]⟩
 else ⟨0,-13758357925,-7987508180,0,0,0,1250249996,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨50231996161,-13053442479,0,0,0,107647339,0,0,0,[],[⟨2,1,286,696373091⟩]⟩
 else ⟨0,-10511678255,-5659389736,0,0,0,1250249996,0,0,[],[]⟩)
 else (if j < 652 then ⟨44555889275,-8507890765,0,0,0,403431133,0,0,0,[],[⟨2,1,286,507275331⟩]⟩
 else (if j < 653 then ⟨0,-7210434760,-4767422410,0,0,0,1250249996,0,0,[],[]⟩
 else ⟨45404403183,-5331258413,0,0,0,403431133,0,0,0,[],[⟨2,1,286,521159211⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-4185883107,-3960560144,0,0,0,1250249996,0,0,[],[]⟩
 else ⟨47015787367,-4434758941,0,0,0,394461968,0,0,0,[],[⟨2,1,286,729538748⟩]⟩)
 else (if j < 661 then ⟨0,-1333713000,-3153697878,0,0,0,1250249996,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-842085285,0,0,0,403431133,0,0,0,[],[⟨2,1,286,609954351⟩]⟩
 else ⟨51521152733,-20255406748,0,0,219904832,0,0,0,0,[],[⟨1,1,162,1805635843⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨53034636778,-16204325399,0,0,0,0,0,0,0,[],[⟨1,2,156,227945128⟩,⟨1,1,162,1797595547⟩]⟩
 else ⟨53841499044,-12153244049,0,0,0,0,0,0,0,[],[⟨1,1,162,2025540675⟩]⟩)
 else (if j < 717 then ⟨45871896220,-9871768776,0,0,127450690,403431133,0,0,0,[],[⟨1,1,162,1671619459⟩]⟩
 else (if j < 721 then ⟨35503149398,-5599593348,0,0,1685749068,361929463,0,0,0,[],[]⟩
 else ⟨0,-3299761655,0,0,1268190804,403431133,0,0,0,[],[⟨1,1,162,197485535⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨49784435749,-20255406748,0,0,0,0,0,0,0,[],[⟨1,2,186,2025540675⟩]⟩
 else (if j < 769 then ⟨49422101382,-21395783680,0,6817968,0,6817968,0,0,0,[],[⟨1,2,186,2521505413⟩]⟩
 else ⟨50267089764,-18278368095,0,0,0,0,0,0,0,[],[⟨1,2,186,2591075933⟩]⟩))
 else (if j < 777 then ⟨43595357070,-9193907027,0,0,0,0,0,0,0,[],[⟨1,2,186,2089524324⟩]⟩
 else (if j < 781 then ⟨39451135056,-3343238919,0,0,0,0,0,0,0,[],[⟨1,2,186,1671619459⟩]⟩
 else ⟨0,-671054183,0,0,0,0,0,0,0,[],[⟨1,2,186,1480749121⟩]⟩))))))))

def p35_e44 : Book := ⟨35,true,false,95995912627,-572438897194,42248055175,9645284476,39280776076,3350271038688,403431133,151366465,⟨1824,18,11,1,0,2,0,0⟩,p35_e44Rates⟩
def p35_e44Root : AcrossRates := ⟨50540693,55708498,430536957,9895267900,423859409,2924436677,4,48⟩

theorem p35_e44_upper : weightedUpper p35_e44 = -15283125016 := by decide +kernel

theorem p35_e44_private : PrivOK p35_e44 := by
  have a : groups.all (fun p => (p35_e44.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_e44Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_e44Test0 : p35_e44Keys0.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_e44Test2 : p35_e44Keys2.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_e44Test4 : p35_e44Keys4.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_e44Test6 : p35_e44Keys6.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_e44Test8 : p35_e44Keys8.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_e44Test10 : p35_e44Keys10.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_e44Test12 : p35_e44Keys12.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_e44Test14 : p35_e44Keys14.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_e44Test16 : p35_e44Keys16.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_e44Test18 : p35_e44Keys18.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_e44Test20 : p35_e44Keys20.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_e44Test22 : p35_e44Keys22.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_e44Test24 : p35_e44Keys24.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_e44Test26 : p35_e44Keys26.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_e44Test28 : p35_e44Keys28.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_e44Test30 : p35_e44Keys30.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_e44Test32 : p35_e44Keys32.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_e44Test34 : p35_e44Keys34.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_e44Test36 : p35_e44Keys36.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_e44Test38 : p35_e44Keys38.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_e44Test40 : p35_e44Keys40.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_e44Test42 : p35_e44Keys42.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_e44Test44 : p35_e44Keys44.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_e44Test46 : p35_e44Keys46.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_e44Test48 : p35_e44Keys48.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_e44Test50 : p35_e44Keys50.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_e44Test52 : p35_e44Keys52.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_e44Test54 : p35_e44Keys54.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_e44Test56 : p35_e44Keys56.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_e44Test58 : p35_e44Keys58.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_e44Test60 : p35_e44Keys60.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_e44Test62 : p35_e44Keys62.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_e44Test64 : p35_e44Keys64.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_e44Test66 : p35_e44Keys66.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_e44Test68 : p35_e44Keys68.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_e44Test70 : p35_e44Keys70.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_e44Test72 : p35_e44Keys72.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_e44Test74 : p35_e44Keys74.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_e44Test76 : p35_e44Keys76.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_e44Test78 : p35_e44Keys78.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_e44Test80 : p35_e44Keys80.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_e44Test82 : p35_e44Keys82.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_e44Test84 : p35_e44Keys84.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_e44Test86 : p35_e44Keys86.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_e44Test88 : p35_e44Keys88.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_e44Test90 : p35_e44Keys90.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_e44Test92 : p35_e44Keys92.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_e44Test94 : p35_e44Keys94.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_e44Test96 : p35_e44Keys96.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_e44Test98 : p35_e44Keys98.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_e44Test100 : p35_e44Keys100.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_e44Test102 : p35_e44Keys102.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_e44Test104 : p35_e44Keys104.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_e44Test106 : p35_e44Keys106.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_e44Test108 : p35_e44Keys108.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_e44Test110 : p35_e44Keys110.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_e44Test112 : p35_e44Keys112.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_e44Test114 : p35_e44Keys114.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_e44Test116 : p35_e44Keys116.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_e44Test118 : p35_e44Keys118.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_e44Test120 : p35_e44Keys120.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_e44Test122 : p35_e44Keys122.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_e44Test124 : p35_e44Keys124.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_e44Test126 : p35_e44Keys126.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_e44Test128 : p35_e44Keys128.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_e44Test130 : p35_e44Keys130.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_e44Test132 : p35_e44Keys132.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_e44Test134 : p35_e44Keys134.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_e44Test136 : p35_e44Keys136.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_e44Test138 : p35_e44Keys138.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_e44Test140 : p35_e44Keys140.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_e44Test142 : p35_e44Keys142.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_e44Test144 : p35_e44Keys144.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_e44Test146 : p35_e44Keys146.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_e44Test148 : p35_e44Keys148.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_e44Test150 : p35_e44Keys150.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_e44Test152 : p35_e44Keys152.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_e44Test154 : p35_e44Keys154.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_e44Test156 : p35_e44Keys156.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_e44Test158 : p35_e44Keys158.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel
private def p35_e44Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_e44Test160 : p35_e44Keys160.all (sevenTest false p35_e44 p35_e44Root) = true := by decide +kernel

theorem p35_e44_checked : SevenChecked false p35_e44 p35_e44Root := by
  apply seven_of_test
  rw [show groups = p35_e44Keys0 ++ p35_e44Keys2 ++ p35_e44Keys4 ++ p35_e44Keys6 ++ p35_e44Keys8 ++ p35_e44Keys10 ++ p35_e44Keys12 ++ p35_e44Keys14 ++ p35_e44Keys16 ++ p35_e44Keys18 ++ p35_e44Keys20 ++ p35_e44Keys22 ++ p35_e44Keys24 ++ p35_e44Keys26 ++ p35_e44Keys28 ++ p35_e44Keys30 ++ p35_e44Keys32 ++ p35_e44Keys34 ++ p35_e44Keys36 ++ p35_e44Keys38 ++ p35_e44Keys40 ++ p35_e44Keys42 ++ p35_e44Keys44 ++ p35_e44Keys46 ++ p35_e44Keys48 ++ p35_e44Keys50 ++ p35_e44Keys52 ++ p35_e44Keys54 ++ p35_e44Keys56 ++ p35_e44Keys58 ++ p35_e44Keys60 ++ p35_e44Keys62 ++ p35_e44Keys64 ++ p35_e44Keys66 ++ p35_e44Keys68 ++ p35_e44Keys70 ++ p35_e44Keys72 ++ p35_e44Keys74 ++ p35_e44Keys76 ++ p35_e44Keys78 ++ p35_e44Keys80 ++ p35_e44Keys82 ++ p35_e44Keys84 ++ p35_e44Keys86 ++ p35_e44Keys88 ++ p35_e44Keys90 ++ p35_e44Keys92 ++ p35_e44Keys94 ++ p35_e44Keys96 ++ p35_e44Keys98 ++ p35_e44Keys100 ++ p35_e44Keys102 ++ p35_e44Keys104 ++ p35_e44Keys106 ++ p35_e44Keys108 ++ p35_e44Keys110 ++ p35_e44Keys112 ++ p35_e44Keys114 ++ p35_e44Keys116 ++ p35_e44Keys118 ++ p35_e44Keys120 ++ p35_e44Keys122 ++ p35_e44Keys124 ++ p35_e44Keys126 ++ p35_e44Keys128 ++ p35_e44Keys130 ++ p35_e44Keys132 ++ p35_e44Keys134 ++ p35_e44Keys136 ++ p35_e44Keys138 ++ p35_e44Keys140 ++ p35_e44Keys142 ++ p35_e44Keys144 ++ p35_e44Keys146 ++ p35_e44Keys148 ++ p35_e44Keys150 ++ p35_e44Keys152 ++ p35_e44Keys154 ++ p35_e44Keys156 ++ p35_e44Keys158 ++ p35_e44Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_e44Test0, p35_e44Test2, p35_e44Test4, p35_e44Test6, p35_e44Test8, p35_e44Test10, p35_e44Test12, p35_e44Test14, p35_e44Test16, p35_e44Test18, p35_e44Test20, p35_e44Test22, p35_e44Test24, p35_e44Test26, p35_e44Test28, p35_e44Test30, p35_e44Test32, p35_e44Test34, p35_e44Test36, p35_e44Test38, p35_e44Test40, p35_e44Test42, p35_e44Test44, p35_e44Test46, p35_e44Test48, p35_e44Test50, p35_e44Test52, p35_e44Test54, p35_e44Test56, p35_e44Test58, p35_e44Test60, p35_e44Test62, p35_e44Test64, p35_e44Test66, p35_e44Test68, p35_e44Test70, p35_e44Test72, p35_e44Test74, p35_e44Test76, p35_e44Test78, p35_e44Test80, p35_e44Test82, p35_e44Test84, p35_e44Test86, p35_e44Test88, p35_e44Test90, p35_e44Test92, p35_e44Test94, p35_e44Test96, p35_e44Test98, p35_e44Test100, p35_e44Test102, p35_e44Test104, p35_e44Test106, p35_e44Test108, p35_e44Test110, p35_e44Test112, p35_e44Test114, p35_e44Test116, p35_e44Test118, p35_e44Test120, p35_e44Test122, p35_e44Test124, p35_e44Test126, p35_e44Test128, p35_e44Test130, p35_e44Test132, p35_e44Test134, p35_e44Test136, p35_e44Test138, p35_e44Test140, p35_e44Test142, p35_e44Test144, p35_e44Test146, p35_e44Test148, p35_e44Test150, p35_e44Test152, p35_e44Test154, p35_e44Test156, p35_e44Test158, p35_e44Test160]

end Erdos151.Order67.Master
