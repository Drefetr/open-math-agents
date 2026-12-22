import order67_lean.master.MiddleRows

/-! Integer prices for H = 31, with 34 ≤ E ≤ 88. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p31_e34Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,337880985,0,1128299037,0,0,[(10,644114762)],[]⟩
 else ⟨0,0,0,0,1780463461,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,71640011,429840067,0,501480079,0,429840067,[(10,748902043)],[]⟩
 else (if j < 57 then ⟨0,0,-675761971,0,337880985,0,1189541985,0,0,[(9,586836701)],[]⟩
 else ⟨-161480226958,0,0,0,337880985,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-1308792746,0,-1922550978,163599093,337880985,0,570030258,0,0,[(9,633465609)],[]⟩
 else ⟨0,-72520507498,0,0,337880985,0,501480079,0,0,[(3,26966321),(9,675049467)],[]⟩)
 else (if j < 62 then ⟨0,-162831750900,0,0,337880985,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-19212428520,-143280022,71640011,429840067,0,506920365,0,429840067,[(9,816388556)],[]⟩
 else ⟨-1002960157,0,-1678722128,0,337880985,0,1194134559,0,0,[(8,556138899)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-72040113479,0,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨-2311752903,0,-2925511135,163599093,337880985,0,671640450,0,0,[(8,604118919)],[]⟩)
 else (if j < 117 then ⟨0,-61326272222,-741201608,0,337880985,0,501480079,0,0,[(5,184653270),(8,517362519)],[]⟩
 else (if j < 118 then ⟨0,-145431750900,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨-1308792746,-27144426020,-2065831000,163599093,337880985,0,501480079,0,429840067,[(8,722425653)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-37908326068,0,0,337880985,0,501480079,0,0,[(8,711175538)],[]⟩
 else ⟨0,-73391637420,0,0,337880985,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-18899429297,-286560045,71640011,429840067,0,513785634,0,429840067,[(8,895889647)],[]⟩
 else (if j < 169 then ⟨-2149200337,0,-2860782313,17910003,337880985,0,1180032110,0,0,[(7,506436009)],[]⟩
 else ⟨-42226742319,0,0,0,337880985,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-3314713060,0,-3928471292,163599093,337880985,0,782666713,0,0,[(7,566387461)],[]⟩
 else ⟨-1002960157,-51756632086,-1744161765,0,370600804,0,580549202,0,0,[(7,622946665)],[]⟩)
 else (if j < 174 then ⟨-1002960157,-126025830585,0,0,337880985,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-2311752903,-32140156755,-3068791157,163599093,337880985,0,501480079,0,0,[(7,702015789)],[]⟩
 else ⟨0,-19426350144,-806641245,0,337880985,0,971833756,0,0,[(7,665809467)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-64691637420,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨-1082560170,-21831288191,-1926320302,135320021,366160057,0,533883849,0,429840067,[(7,837730625)],[]⟩)
 else (if j < 181 then ⟨0,-16919948161,0,0,337880985,0,930346959,0,0,[(7,746066347)],[]⟩
 else (if j < 182 then ⟨0,-43578266261,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨0,-18662214740,-429840067,71640011,429840067,0,501480079,0,429840067,[(7,955305405)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-3008880471,0,-3684642442,0,337880985,0,1057147530,0,0,[(6,464045492)],[]⟩
 else ⟨-27320056740,0,0,0,337880985,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-4317673217,0,-4931431449,163599093,337880985,0,1004968462,0,0,[(6,516078850)],[]⟩
 else (if j < 229 then ⟨-2005920314,-38284045147,-2747121922,0,370600804,0,615461278,0,0,[(6,588034589)],[]⟩
 else ⟨-2005920314,-104613989957,0,0,337880985,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-3314713060,-27990790655,-4071751314,163599093,337880985,0,741886830,0,0,[(6,676893888)],[]⟩
 else ⟨-1002960157,-21833341878,-1809601402,0,337880985,0,751524379,0,0,[(6,638041191)],[]⟩)
 else (if j < 234 then ⟨-1002960157,-54988677263,0,0,337880985,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-2311752903,-24903271615,-3212071180,163599093,337880985,0,583326967,0,429840067,[(6,620168901)],[]⟩
 else ⟨0,-19326939896,-872080883,0,337880985,0,696763357,0,0,[(6,709861006)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-37778266261,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨-573120090,-20748728021,-1432800224,71640011,429840067,0,553242654,0,429840067,[(6,650253214)],[]⟩)
 else (if j < 241 then ⟨0,-16820537913,0,0,337880985,0,694565964,0,0,[(6,725965502)],[]⟩
 else (if j < 242 then ⟨0,-28671580681,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨0,-18398232153,-573120090,71640011,417682975,0,501480079,0,417682975,[(6,702015789)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-5320633375,0,-6323593532,163599093,337880985,0,1128341366,0,0,[(5,186887853)],[]⟩
 else ⟨-18376045392,0,0,0,337880985,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-3524144378,-30899313241,-5369737437,64407988,437072090,0,501480079,0,0,[(5,702015789)],[]⟩
 else (if j < 288 then ⟨-3008880471,-81196229014,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨-2579040404,-26151609014,-3582000561,71640011,429840067,0,568376832,0,429840067,[(5,654684644)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-2005920314,-44282756949,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨-1002960157,-22061129817,-2005920314,0,501480079,0,501480079,0,0,[(5,771445141)],[]⟩)
 else (if j < 294 then ⟨-1002960157,-31309626156,0,0,337880985,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-1576080247,-23064089974,-2435760382,71640011,429840067,0,559687588,1470980546,429840067,[(10,643808280)],[]⟩
 else ⟨0,-19554727834,-1002960157,0,501480079,0,501480079,0,0,[(5,751506753)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-22095564403,-18797689580,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨-573120090,-20557687991,-1576080247,71640011,429840067,0,501480079,1944027913,429840067,[(10,702015789)],[]⟩)
 else (if j < 301 then ⟨0,-17735251984,-327198187,32719819,468760260,0,517769712,0,196318912,[(5,628423391),(9,57302764)],[]⟩
 else (if j < 302 then ⟨0,-19727569333,0,0,337880985,0,0,0,0,[],[]⟩
 else ⟨0,-18280134680,-716400112,71640011,429840067,0,501480079,1835000190,429840067,[(10,702015789)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-1254165912,0,-18184015229,1071065168,132430699,337880985,2725641664,0,0,[(3,288630882)],[]⟩
 else ⟨-10893882800,0,0,71640011,0,337880985,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-1376090985,-37961884924,-18570801701,1203495867,0,337880985,1836538022,0,0,[],[]⟩
 else (if j < 344 then ⟨6948164222,-101455641850,0,71640011,0,337880985,0,0,0,[],[]⟩
 else ⟨3174502419,-25122239327,-13182379713,751861757,451634111,337880985,1660843369,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨7807844356,-49648861054,0,71640011,0,337880985,0,0,0,[],[]⟩
 else ⟨4112022939,-23252018144,-12179419556,751861757,451634111,337880985,1256896071,0,0,[],[]⟩)
 else (if j < 352 then ⟨8524244469,-31663534010,0,71640011,0,337880985,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5881821901,-18991575670,-10201550983,647826951,467994020,337880985,932375484,0,0,[(4,944787877)],[]⟩
 else ⟨9200006439,-22292351361,0,71640011,0,337880985,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6801793693,-12797991193,-7257111408,447135046,484353929,337880985,721014293,0,0,[(4,482481574)],[]⟩
 else ⟨9875768410,-16399336983,0,71640011,0,337880985,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-7824889941,-5271760099,233469935,684219704,337880985,957323899,0,0,[(4,246171968)],[]⟩
 else (if j < 392 then ⟨0,-12245406741,0,71640011,0,337880985,0,0,0,[],[]⟩
 else ⟨3911103166,0,-19552371318,975798484,132430699,0,3389406054,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-6904447590,0,0,71640011,0,337880985,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-2272303643,-40168146393,-19799870492,1190152430,0,337880985,2195737107,0,0,[],[]⟩
 else ⟨5945204065,-85353881457,0,71640011,0,337880985,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-1008206270,-36317683333,-18094585898,1149330323,54165544,337880985,1203495867,0,0,[],[]⟩
 else (if j < 404 then ⟨6804884199,-42529301004,0,71640011,0,337880985,0,0,0,[],[]⟩
 else ⟨3109062782,-24620998156,-13182379713,751861757,451634111,337880985,1476275412,0,0,[(3,733767539)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨7664564334,-27681320763,0,71640011,0,337880985,0,0,0,[],[]⟩
 else ⟨5634320794,-19178367615,-10988616437,553394570,650101297,337880985,1307293406,0,0,[(3,965159809)],[]⟩)
 else (if j < 412 then ⟨8524244469,-19827490575,0,71640011,0,337880985,0,0,0,[],[]⟩
 else (if j < 413 then ⟨7254679200,-15429516186,-9787517359,468039834,735456033,337880985,1166717055,0,0,[(3,36778812)],[]⟩
 else ⟨9200006439,-14697753143,0,71640011,0,337880985,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨9329867509,-10636459629,-7583407479,274832424,833396760,324537548,869367524,0,0,[(2,949934398),(3,318707093)],[]⟩
 else ⟨9875768410,-11052674198,0,71640011,0,337880985,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-6420582287,-5089623679,142401725,775287914,337880985,1147233953,0,0,[(3,911493525)],[]⟩
 else (if j < 452 then ⟨0,-8255971531,0,71640011,0,337880985,0,0,0,[],[]⟩
 else ⟨2697980891,-41108303942,-22424088317,1119258814,84237053,0,2496391223,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨11078931314,-71008818302,0,71640011,0,0,0,0,0,[],[]⟩
 else ⟨7694822835,-26032907326,-14086404217,568212455,635283412,21815591,2377920784,0,0,[],[]⟩)
 else (if j < 460 then ⟨8227220123,-35619428836,0,71640011,0,236826982,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5834760933,-21178456899,-12564696684,481754559,721741308,239893440,1889409669,0,0,[(3,437611286)],[]⟩
 else ⟨6661604177,-22887187388,0,71640011,0,337880985,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5749618973,-18017203594,-11316250926,384563153,818932714,337880985,1474884072,0,0,[(2,1252218176)],[]⟩
 else ⟨7521284312,-16697550617,0,71640011,0,337880985,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨7041741006,-15499110339,-10345719454,336369507,867126360,337880985,1210939809,0,0,[(2,995770431)],[]⟩
 else (if j < 472 then ⟨8380964446,-12639896500,0,71640011,0,337880985,0,0,0,[],[]⟩
 else ⟨8333863039,-13219383300,-9375187981,288175861,915320006,337880985,1087724977,0,0,[(2,739322686)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9200006439,-9634687664,0,71640011,0,337880985,0,0,0,[],[]⟩
 else ⟨8123201848,-8702527573,-6830400304,155745162,872027943,337880985,976651070,0,0,[(5,226844798)],[]⟩)
 else (if j < 480 then ⟨-20217266007,-2934624434,0,71640011,0,337880985,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5021164837,-5232903701,23314463,912285179,337880985,1453190097,0,0,[(5,213739857)],[]⟩
 else ⟨0,-5263895123,0,71640011,0,337880985,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-16032050409,-11393944666,0,0,0,1203495867,0,0,[],[]⟩
 else ⟨-2989145422,-57190654391,0,1821969649,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-13079673693,-10534264532,0,0,0,1203495867,0,0,[],[]⟩
 else (if j < 520 then ⟨12524132287,-15490950694,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-10556576094,-9674584397,0,0,0,1203495867,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨6518324154,-11454230328,0,0,0,337880985,0,0,0,[],[]⟩
 else ⟨0,-8056243766,-8814904262,0,0,0,1203495867,0,0,[],[]⟩)
 else (if j < 528 then ⟨7378004289,-8817768327,0,0,0,337880985,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-5887122319,-7955224128,0,0,0,1203495867,0,0,[],[]⟩
 else ⟨8237684424,-6773566949,0,0,0,337880985,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-3857563341,-7095543993,0,0,0,1203495867,0,0,[],[]⟩
 else ⟨7912843315,-4729365570,0,0,0,337880985,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-2575275651,-6235863858,0,0,0,1203495867,0,0,[],[]⟩
 else (if j < 540 then ⟨2849917230,-2685164192,0,0,0,337880985,0,0,0,[],[]⟩
 else ⟨0,-1595145199,-5376183723,0,0,0,1203495867,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-2220324472,0,0,0,337880985,0,0,0,[],[]⟩
 else ⟨-411087851,-49260162766,0,1491532498,623750950,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-12627114072,-10677544554,0,0,0,1203495867,0,0,[],[]⟩
 else (if j < 580 then ⟨12458692649,-11269435207,0,0,729876329,0,0,0,0,[],[]⟩
 else ⟨0,-9927443049,-9817864419,0,0,0,1203495867,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨11470597892,-9103666686,0,0,729740300,120350955,0,0,0,[],[]⟩
 else ⟨0,-7427110721,-8958184285,0,0,0,1203495867,0,0,[],[]⟩)
 else (if j < 588 then ⟨12421508566,-6585897593,0,0,675698618,118607278,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-5211360348,-8098504150,0,0,0,1203495867,0,0,[],[]⟩
 else ⟨12171715579,-4690596927,0,0,626021590,155744564,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-3181801370,-7238824015,0,0,0,1203495867,0,0,[],[]⟩
 else ⟨8687812124,-5196305440,0,0,625415192,337880985,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-1899513680,-6379143881,0,0,0,1203495867,0,0,[],[]⟩
 else (if j < 600 then ⟨828425875,-3832752943,0,0,765873858,337880985,0,0,0,[],[]⟩
 else ⟨0,-919383229,-5519463746,0,0,0,1203495867,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-1107902683,0,0,152184241,337880985,0,0,0,[],[]⟩
 else ⟨13681257434,-12067679278,0,0,0,0,0,0,0,[],[⟨2,1,286,429334807⟩]⟩)
 else (if j < 641 then ⟨0,-9298310004,-9961144442,0,0,0,1203495867,0,0,[],[]⟩
 else (if j < 644 then ⟨14684646461,-9285587246,0,0,0,0,0,0,0,[],[⟨1,2,122,94692316⟩,⟨3,1,435,261906344⟩]⟩
 else ⟨0,-6797977676,-9101464307,0,0,0,1203495867,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨13991881781,-7441002619,0,0,0,95520015,0,0,0,[],[⟨2,1,286,417302656⟩]⟩
 else ⟨0,-4535598378,-8241784172,0,0,0,1203495867,0,0,[],[]⟩)
 else (if j < 652 then ⟨13452064588,-5553466626,0,0,0,156499612,0,0,0,[],[⟨2,1,286,382595747⟩]⟩
 else (if j < 653 then ⟨0,-2506039400,-7382104038,0,0,0,1203495867,0,0,[],[]⟩
 else ⟨11674350883,-4583889970,0,0,0,229001172,0,0,0,[],[⟨2,1,286,385034663⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1223751710,-6554583439,0,0,0,1203495867,0,0,[],[]⟩
 else ⟨5298178592,-2483598930,0,0,0,250620586,0,0,0,[],[⟨2,1,286,342245003⟩]⟩)
 else (if j < 661 then ⟨0,-243621258,-6554583439,0,0,0,1203495867,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1550805490,0,0,0,337880985,0,0,0,[],[⟨1,1,136,451265669⟩]⟩
 else ⟨13874841003,-10436120464,0,0,624434156,0,0,0,0,[],[⟨1,1,162,419177890⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨14734521137,-8348896371,0,0,624434156,0,0,0,0,[],[⟨1,1,162,419177890⟩]⟩
 else ⟨14984694164,-7384647400,0,0,1138776655,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨15944864945,-6005359952,0,0,1006196502,0,0,0,0,[],[⟨1,1,162,164669659⟩]⟩
 else (if j < 721 then ⟨8230084816,-4627507698,0,0,1077788895,125310293,0,0,0,[],[]⟩
 else ⟨0,-6444825085,0,0,1033445171,226279811,0,0,0,[],[⟨1,1,162,216463376⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨11045678510,-16579749493,0,0,0,0,0,0,0,[],[⟨1,2,186,1657974949⟩]⟩
 else (if j < 769 then ⟨12028049745,-14451994830,0,0,0,0,0,0,0,[],[⟨1,2,186,1637526433⟩]⟩
 else ⟨13450331355,-11891756156,0,0,0,0,0,0,0,[],[⟨1,2,186,1543759520⟩]⟩))
 else (if j < 777 then ⟨11167811662,-7459391736,0,0,0,0,0,0,0,[],[⟨1,2,186,1316269340⟩]⟩
 else (if j < 781 then ⟨3448726659,-4627507698,0,0,0,0,0,0,0,[],[⟨1,2,186,1203099187⟩]⟩
 else ⟨0,-6213624848,0,0,0,0,0,0,0,[],[⟨1,2,186,1405500548⟩]⟩))))))))

def p31_e34 : Book := ⟨31,true,false,-127928058361,-220777469136,0,1682996637,16700336696,291900000000,337880985,71640011,⟨110,18,12,1,0,1,0,24⟩,p31_e34Rates⟩
def p31_e34Root : RootRates := ⟨0,0,88⟩

theorem p31_e34_upper : weightedUpper p31_e34 = -1341270950 := by decide +kernel

theorem p31_e34_private : PrivOK p31_e34 := by
  have a : groups.all (fun p => (p31_e34.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p31_e34Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p31_e34Test0 : p31_e34Keys0.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p31_e34Test2 : p31_e34Keys2.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p31_e34Test4 : p31_e34Keys4.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p31_e34Test6 : p31_e34Keys6.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p31_e34Test8 : p31_e34Keys8.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p31_e34Test10 : p31_e34Keys10.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p31_e34Test12 : p31_e34Keys12.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p31_e34Test14 : p31_e34Keys14.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p31_e34Test16 : p31_e34Keys16.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p31_e34Test18 : p31_e34Keys18.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p31_e34Test20 : p31_e34Keys20.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p31_e34Test22 : p31_e34Keys22.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p31_e34Test24 : p31_e34Keys24.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p31_e34Test26 : p31_e34Keys26.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p31_e34Test28 : p31_e34Keys28.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p31_e34Test30 : p31_e34Keys30.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p31_e34Test32 : p31_e34Keys32.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p31_e34Test34 : p31_e34Keys34.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p31_e34Test36 : p31_e34Keys36.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p31_e34Test38 : p31_e34Keys38.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p31_e34Test40 : p31_e34Keys40.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p31_e34Test42 : p31_e34Keys42.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p31_e34Test44 : p31_e34Keys44.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p31_e34Test46 : p31_e34Keys46.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p31_e34Test48 : p31_e34Keys48.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p31_e34Test50 : p31_e34Keys50.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p31_e34Test52 : p31_e34Keys52.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p31_e34Test54 : p31_e34Keys54.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p31_e34Test56 : p31_e34Keys56.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p31_e34Test58 : p31_e34Keys58.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p31_e34Test60 : p31_e34Keys60.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p31_e34Test62 : p31_e34Keys62.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p31_e34Test64 : p31_e34Keys64.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p31_e34Test66 : p31_e34Keys66.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p31_e34Test68 : p31_e34Keys68.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p31_e34Test70 : p31_e34Keys70.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p31_e34Test72 : p31_e34Keys72.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p31_e34Test74 : p31_e34Keys74.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p31_e34Test76 : p31_e34Keys76.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p31_e34Test78 : p31_e34Keys78.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p31_e34Test80 : p31_e34Keys80.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p31_e34Test82 : p31_e34Keys82.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p31_e34Test84 : p31_e34Keys84.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p31_e34Test86 : p31_e34Keys86.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p31_e34Test88 : p31_e34Keys88.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p31_e34Test90 : p31_e34Keys90.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p31_e34Test92 : p31_e34Keys92.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p31_e34Test94 : p31_e34Keys94.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p31_e34Test96 : p31_e34Keys96.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p31_e34Test98 : p31_e34Keys98.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p31_e34Test100 : p31_e34Keys100.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p31_e34Test102 : p31_e34Keys102.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p31_e34Test104 : p31_e34Keys104.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p31_e34Test106 : p31_e34Keys106.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p31_e34Test108 : p31_e34Keys108.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p31_e34Test110 : p31_e34Keys110.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p31_e34Test112 : p31_e34Keys112.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p31_e34Test114 : p31_e34Keys114.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p31_e34Test116 : p31_e34Keys116.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p31_e34Test118 : p31_e34Keys118.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p31_e34Test120 : p31_e34Keys120.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p31_e34Test122 : p31_e34Keys122.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p31_e34Test124 : p31_e34Keys124.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p31_e34Test126 : p31_e34Keys126.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p31_e34Test128 : p31_e34Keys128.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p31_e34Test130 : p31_e34Keys130.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p31_e34Test132 : p31_e34Keys132.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p31_e34Test134 : p31_e34Keys134.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p31_e34Test136 : p31_e34Keys136.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p31_e34Test138 : p31_e34Keys138.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p31_e34Test140 : p31_e34Keys140.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p31_e34Test142 : p31_e34Keys142.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p31_e34Test144 : p31_e34Keys144.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p31_e34Test146 : p31_e34Keys146.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p31_e34Test148 : p31_e34Keys148.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p31_e34Test150 : p31_e34Keys150.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p31_e34Test152 : p31_e34Keys152.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p31_e34Test154 : p31_e34Keys154.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p31_e34Test156 : p31_e34Keys156.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p31_e34Test158 : p31_e34Keys158.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel
private def p31_e34Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p31_e34Test160 : p31_e34Keys160.all (middleTest p31_e34 p31_e34Root) = true := by decide +kernel

theorem p31_e34_checked : MiddleChecked p31_e34 p31_e34Root := by
  apply middle_of_test
  rw [show groups = p31_e34Keys0 ++ p31_e34Keys2 ++ p31_e34Keys4 ++ p31_e34Keys6 ++ p31_e34Keys8 ++ p31_e34Keys10 ++ p31_e34Keys12 ++ p31_e34Keys14 ++ p31_e34Keys16 ++ p31_e34Keys18 ++ p31_e34Keys20 ++ p31_e34Keys22 ++ p31_e34Keys24 ++ p31_e34Keys26 ++ p31_e34Keys28 ++ p31_e34Keys30 ++ p31_e34Keys32 ++ p31_e34Keys34 ++ p31_e34Keys36 ++ p31_e34Keys38 ++ p31_e34Keys40 ++ p31_e34Keys42 ++ p31_e34Keys44 ++ p31_e34Keys46 ++ p31_e34Keys48 ++ p31_e34Keys50 ++ p31_e34Keys52 ++ p31_e34Keys54 ++ p31_e34Keys56 ++ p31_e34Keys58 ++ p31_e34Keys60 ++ p31_e34Keys62 ++ p31_e34Keys64 ++ p31_e34Keys66 ++ p31_e34Keys68 ++ p31_e34Keys70 ++ p31_e34Keys72 ++ p31_e34Keys74 ++ p31_e34Keys76 ++ p31_e34Keys78 ++ p31_e34Keys80 ++ p31_e34Keys82 ++ p31_e34Keys84 ++ p31_e34Keys86 ++ p31_e34Keys88 ++ p31_e34Keys90 ++ p31_e34Keys92 ++ p31_e34Keys94 ++ p31_e34Keys96 ++ p31_e34Keys98 ++ p31_e34Keys100 ++ p31_e34Keys102 ++ p31_e34Keys104 ++ p31_e34Keys106 ++ p31_e34Keys108 ++ p31_e34Keys110 ++ p31_e34Keys112 ++ p31_e34Keys114 ++ p31_e34Keys116 ++ p31_e34Keys118 ++ p31_e34Keys120 ++ p31_e34Keys122 ++ p31_e34Keys124 ++ p31_e34Keys126 ++ p31_e34Keys128 ++ p31_e34Keys130 ++ p31_e34Keys132 ++ p31_e34Keys134 ++ p31_e34Keys136 ++ p31_e34Keys138 ++ p31_e34Keys140 ++ p31_e34Keys142 ++ p31_e34Keys144 ++ p31_e34Keys146 ++ p31_e34Keys148 ++ p31_e34Keys150 ++ p31_e34Keys152 ++ p31_e34Keys154 ++ p31_e34Keys156 ++ p31_e34Keys158 ++ p31_e34Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p31_e34Test0, p31_e34Test2, p31_e34Test4, p31_e34Test6, p31_e34Test8, p31_e34Test10, p31_e34Test12, p31_e34Test14, p31_e34Test16, p31_e34Test18, p31_e34Test20, p31_e34Test22, p31_e34Test24, p31_e34Test26, p31_e34Test28, p31_e34Test30, p31_e34Test32, p31_e34Test34, p31_e34Test36, p31_e34Test38, p31_e34Test40, p31_e34Test42, p31_e34Test44, p31_e34Test46, p31_e34Test48, p31_e34Test50, p31_e34Test52, p31_e34Test54, p31_e34Test56, p31_e34Test58, p31_e34Test60, p31_e34Test62, p31_e34Test64, p31_e34Test66, p31_e34Test68, p31_e34Test70, p31_e34Test72, p31_e34Test74, p31_e34Test76, p31_e34Test78, p31_e34Test80, p31_e34Test82, p31_e34Test84, p31_e34Test86, p31_e34Test88, p31_e34Test90, p31_e34Test92, p31_e34Test94, p31_e34Test96, p31_e34Test98, p31_e34Test100, p31_e34Test102, p31_e34Test104, p31_e34Test106, p31_e34Test108, p31_e34Test110, p31_e34Test112, p31_e34Test114, p31_e34Test116, p31_e34Test118, p31_e34Test120, p31_e34Test122, p31_e34Test124, p31_e34Test126, p31_e34Test128, p31_e34Test130, p31_e34Test132, p31_e34Test134, p31_e34Test136, p31_e34Test138, p31_e34Test140, p31_e34Test142, p31_e34Test144, p31_e34Test146, p31_e34Test148, p31_e34Test150, p31_e34Test152, p31_e34Test154, p31_e34Test156, p31_e34Test158, p31_e34Test160]

end Erdos151.Order67.Master
