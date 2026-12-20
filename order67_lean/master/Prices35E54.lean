import order67_lean.master.AcrossCheck

/-! Integer prices for H = 35 at 54 ≤ E ≤ 82. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p35_e54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,88154079,1866955843,0,3205263158,0,528924471,[],[]⟩
 else ⟨0,0,0,0,2697366873,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,2741148642,464114516,0,3205263158,9939519834,2747368421,[],[]⟩
 else (if j < 57 then ⟨-673268167,0,-5256231169,261250551,1813130941,0,3205263158,0,1567503306,[],[]⟩
 else ⟨-295255329968,0,0,0,464114516,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-18436432706,0,-6410526316,2741148642,464114516,0,3205263158,7150611977,2747368421,[],[]⟩
 else ⟨0,-44756644649,-176308157,66986924,1791927605,0,3205263158,0,401921544,[],[]⟩)
 else (if j < 62 then ⟨0,-297111788031,0,0,464114516,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-88095030209,-5482297284,2666561861,464114516,0,3205263158,4150920205,2672781640,[],[]⟩
 else ⟨-12963828615,0,-21594620374,1357860193,1759306039,0,3205263158,0,2659271495,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-138927664984,0,0,0,464114516,0,0,0,0,[],[]⟩
 else ⟨-19072069819,0,-12821052632,2389592621,464114516,0,3205263158,0,0,[(2,438563183)],[]⟩)
 else (if j < 117 then ⟨-371734036,-49190110949,-4781942788,185867018,1738102703,0,3205263158,0,1115202109,[],[]⟩
 else (if j < 118 then ⟨-371734036,-279340053995,0,185867018,464114516,0,0,0,0,[],[]⟩
 else ⟨-16590955060,-90357568651,-11892823600,2457707774,464114516,0,3205263158,0,2463927553,[(11,144871564)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-43746765998,-568239905,63788402,1716899367,0,3205263158,0,382730411,[],[]⟩
 else ⟨0,-140784123047,0,0,464114516,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-86939231258,-10964594568,2646416492,464114516,0,3205263158,0,2652636271,[(7,54364428)],[]⟩
 else (if j < 169 then ⟨-18119269167,0,-29049799749,1627560920,1445556849,0,3205263158,0,2615223032,[],[]⟩
 else ⟨-86818443323,0,0,0,464114516,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-20683292945,0,-19231578947,2159984852,464114516,0,3205263158,0,0,[],[]⟩
 else ⟨-12275939255,-76837100900,-20540799149,1234182257,1684277801,0,3205263158,0,2460565321,[],[]⟩)
 else (if j < 174 then ⟨-3997995919,-254315796194,0,0,464114516,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-19320125646,-94261854063,-18303349916,2367843437,464114516,0,3205263158,0,2374063216,[],[]⟩
 else ⟨-2317629056,-51937617695,-7678798133,391412129,1663074465,0,3205263158,0,1596591858,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-371734036,-131898256029,0,0,464114516,0,0,0,0,[],[]⟩
 else ⟨-18124756352,-93692824624,-17375120884,2596676773,464114516,0,3205263158,0,2602896552,[],[]⟩)
 else (if j < 181 then ⟨0,-42736887347,-960171652,60589880,1641871129,0,3205263158,0,363539279,[],[]⟩
 else (if j < 182 then ⟨0,-88674901386,0,0,464114516,0,0,0,0,[],[]⟩
 else ⟨0,-87851227664,-16446891852,2741148642,464114516,0,3205263158,0,2747368421,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-21895204379,0,-33745968446,1700189456,1230343755,0,3205263158,0,0,[],[]⟩
 else ⟨-60763832492,0,0,0,464114516,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-22634985607,0,-25642105263,1972935775,464114516,0,3205263158,0,0,[(6,2058219988)],[]⟩
 else (if j < 229 then ⟨-13792439777,-74775683996,-20718098465,984034408,1630452899,0,3205263158,0,2156592570,[],[]⟩
 else ⟨-8146758903,-220471511323,0,0,464114516,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-22298957852,-96931006382,-24713876232,2309186803,464114516,0,3205263158,18021934028,0,[],[]⟩
 else ⟨-10774880112,-71279743492,-18267223250,1008858097,1609249563,0,3205263158,0,2160212924,[],[]⟩)
 else (if j < 234 then ⟨-4520497021,-118863626027,0,0,464114516,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-20000875201,-94973279760,-23785647200,2400180969,464114516,0,3205263158,0,2406400748,[(11,829636671)],[]⟩
 else ⟨-2619163187,-51337391791,-8826317890,391412129,1588046227,0,3205263158,0,0,[(2,358602872)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-894235138,-82576823007,0,0,464114516,0,0,0,0,[],[]⟩
 else ⟨-18858213050,-94627046817,-22857418168,2635602697,464114516,0,3205263158,0,2641822476,[],[]⟩)
 else (if j < 241 then ⟨0,-41727008696,-1352103400,57391358,1566842891,0,3205263158,0,344348147,[],[]⟩
 else (if j < 242 then ⟨0,-62620290555,0,0,464114516,0,0,0,0,[],[]⟩
 else ⟨0,-87677726911,-21929189137,2732473604,464114516,0,3205263158,0,2738693383,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-23503181057,0,-34044143462,1458675586,1187721017,0,3205263158,0,2188501865,[],[]⟩
 else ⟨-45131065994,0,0,0,464114516,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-22088126873,-91485590980,-34162524714,1668949736,1225968576,0,3205263158,0,2437023575,[],[]⟩
 else (if j < 288 then ⟨-12295521887,-178329700484,0,0,464114516,0,0,0,0,[],[]⟩
 else ⟨-12191769559,-69094452609,-18295105954,746258864,1555424661,0,3205263158,0,1843788789,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-8669260005,-101680233040,0,0,464114516,0,0,0,0,[],[]⟩
 else ⟨-5042998122,-53873335555,-9331016095,225795303,1586871254,0,3205263158,0,1354771821,[(5,6046472)],[]⟩)
 else (if j < 294 then ⟨-5042998122,-73712902638,0,0,464114516,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-20931476904,-96371798866,-29267944484,2463750019,464114516,0,3205263158,0,2469969798,[],[]⟩
 else ⟨-3492756431,-47129416312,-6374776412,211024650,1513017989,0,3205263158,0,1266147903,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-3492756431,-57397101448,0,0,464114516,0,0,0,0,[],[]⟩
 else ⟨-21929189137,-97160149494,-28339715452,2741148642,464114516,0,3205263158,0,2747368421,[],[]⟩)
 else (if j < 301 then ⟨0,-40717130044,-1744035147,54192836,1491814653,0,3205263158,0,325157014,[],[]⟩
 else (if j < 302 then ⟨0,-46987524057,0,0,464114516,0,0,0,0,[],[]⟩
 else ⟨0,-87851227664,-27411486421,2741148642,464114516,0,3205263158,0,2747368421,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨2204358838,0,-36169546629,1953358008,1251905150,464114516,3205263158,0,0,[],[]⟩
 else ⟨-7410178626,0,0,457894737,0,464114516,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨7407752714,-58982131603,-28484012332,1675887436,1411968797,464114516,3205263158,0,0,[],[]⟩
 else (if j < 344 then ⟨17151694311,-133044458399,0,457894737,0,464114516,0,0,0,[],[]⟩
 else ⟨13232890332,-48884463469,-20872330981,1320698898,1720100568,464114516,3205263158,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨20135323618,-65326098203,0,457894737,0,464114516,0,0,0,[],[]⟩
 else ⟨21779658212,-29167618953,-8458873522,625306576,1405826337,464114516,3205263158,0,0,[],[]⟩)
 else (if j < 352 then ⟨23118952925,-40683520514,0,457894737,0,464114516,0,0,0,[],[]⟩
 else (if j < 353 then ⟨28044484078,-16857425528,-1057848942,215157006,1374379744,464114516,3205263158,0,0,[],[]⟩
 else ⟨26102582232,-26870417016,0,457894737,0,464114516,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨31628339289,-11328269833,2676062744,140128768,1250574949,464114516,3205263158,0,0,[],[]⟩
 else ⟨29086211539,-17389103194,0,457894737,0,464114516,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-7539211704,6409974431,65100530,1416786416,464114516,3205263158,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-10073684211,0,457894737,0,464114516,0,0,0,[],[]⟩
 else ⟨5312025619,0,-45099065232,2106626819,1098636339,0,3205263158,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-49113748989,0,0,8909848645,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨9404455115,-66617347434,-39592532450,1968026796,1237236362,0,3205263158,0,0,[],[]⟩
 else ⟨21485511586,-118695705308,0,457894737,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨8531201582,-54072628020,-27650313499,1521908119,1290568800,464114516,3205263158,0,0,[],[]⟩
 else (if j < 404 then ⟨17043308640,-63046001863,0,457894737,0,464114516,0,0,0,[],[]⟩
 else ⟨13124504661,-47398198818,-22708891890,1320698898,1518891347,464114516,3205263158,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨20026937947,-41269375801,0,457894737,0,464114516,0,0,0,[],[]⟩
 else ⟨22450038847,-27231889195,-10308891394,527960788,1627652675,464114516,3205263158,0,0,[(8,14751581)],[]⟩)
 else (if j < 412 then ⟨23010567254,-28828719553,0,457894737,0,464114516,0,0,0,[],[]⟩
 else (if j < 413 then ⟨26946674915,-19402792013,-4774160723,338834943,1500849656,464114516,3205263158,0,0,[(4,109386956)],[]⟩
 else ⟨25994196561,-20170874081,0,457894737,0,464114516,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨30530530126,-13184139374,-551885,263806705,1262128704,464114516,3670096465,0,0,[(2,269882141)],[]⟩
 else ⟨28977825868,-13404433997,0,457894737,0,464114516,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-13430986995,829178109,418205812,1336233310,464114516,3205263158,0,0,[(9,57481313)],[]⟩
 else (if j < 452 then ⟨0,-7718796992,0,457894737,0,464114516,0,0,0,[],[]⟩
 else ⟨5043362397,-74436686424,-46772911105,2126661513,1078601645,0,8936736778,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨18393496607,-111158128703,0,457894737,0,0,0,0,0,[],[]⟩
 else ⟨9939635549,-65037211113,-40742753524,1887581033,1317682125,0,6289525849,0,0,[],[]⟩)
 else (if j < 460 then ⟨21377125914,-55817432482,0,457894737,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨11837880437,-52645887423,-31253930726,1521908119,1317682125,250672983,4231096745,0,0,[],[]⟩
 else ⟨16934922968,-39713183018,0,457894737,0,464114516,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨15119429245,-41179486092,-22442142544,1057785116,1580595907,464114516,3878187051,0,0,[],[]⟩
 else ⟨19918552275,-29241014600,0,457894737,0,464114516,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨20758146610,-30529790286,-16306593825,680582363,1783066226,464114516,3636478172,0,0,[],[]⟩
 else (if j < 472 then ⟨22902181582,-21715838976,0,457894737,0,464114516,0,0,0,[],[]⟩
 else ⟨25883401666,-21835916777,-10106650595,458195890,1623002579,464114516,3499678403,0,0,[(3,84337973)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨25885810889,-15704512124,0,457894737,0,464114516,0,0,0,[],[]⟩
 else ⟨31199771576,-12845523117,-5482849169,166603314,1644205915,464114516,3513805058,0,0,[(2,731253506)],[]⟩)
 else (if j < 480 then ⟨25907471723,-10135103360,0,457894737,0,464114516,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-17297576073,-4940685986,636575999,1367266155,464114516,3205263158,0,0,[],[]⟩
 else ⟨0,0,0,0,457894737,464114516,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-23547925944,-20439923491,0,0,0,3205263158,0,0,[],[]⟩
 else ⟨-6703479059,-105095205081,0,3581468486,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-19786124081,-17707622965,0,0,0,3205263158,0,0,[],[]⟩
 else (if j < 520 then ⟨24931898137,-28447481890,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-16187514732,-15035156346,0,0,0,3205263158,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨27915527444,-19074287774,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-12854833327,-13749833548,0,0,0,3205263158,0,0,[],[]⟩)
 else (if j < 528 then ⟨30899156751,-12256919581,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-10438526959,-12821604517,0,0,0,3205263158,0,0,[],[]⟩
 else ⟨28614071285,-10409118271,0,0,0,329294673,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-8022220592,-11893375485,0,0,0,3205263158,0,0,[],[]⟩
 else ⟨28962250276,-7536985555,0,0,0,464114516,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5605914224,-10965146454,0,0,0,3205263158,0,0,[],[]⟩
 else (if j < 540 then ⟨33436225679,-2876290260,0,0,0,400863687,0,0,0,[],[]⟩
 else ⟨0,-3712916127,-10036917422,0,0,0,3205263158,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,464114516,0,0,0,[],[]⟩
 else ⟨-7443912224,-106991347562,0,3660474423,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-18988096110,-21088588896,0,0,0,3205263158,0,0,[],[]⟩
 else (if j < 580 then ⟨22478307824,-22842893934,0,293150580,0,0,0,0,0,[],[]⟩
 else ⟨0,-15259285700,-20160359864,0,0,0,3205263158,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨27498780052,-12474598605,0,0,469947362,0,0,0,0,[],[]⟩
 else ⟨0,-11926604296,-19232130833,0,0,0,3205263158,0,0,[],[]⟩)
 else (if j < 588 then ⟨30262643182,-9141917201,0,0,671913049,33007994,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-9510297928,-18303901801,0,0,0,3205263158,0,0,[],[]⟩
 else ⟨28556861967,-9483349545,0,0,1254462106,326096151,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7093991560,-17375672769,0,0,0,3205263158,0,0,[],[]⟩
 else ⟨32289765180,-4860992091,0,0,950620128,264627895,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-4677685192,-16447443738,0,0,0,3205263158,0,0,[],[]⟩
 else (if j < 600 then ⟨28958168328,-4567236581,0,67523366,921371873,464114516,0,0,0,[],[]⟩
 else ⟨0,-3307995366,-15519214706,0,0,0,3205263158,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-523308271,0,0,744038668,464114516,0,0,0,[],[]⟩
 else ⟨27165165226,-22849836373,0,278516872,0,0,0,0,0,[],[⟨1,2,122,807278396⟩]⟩)
 else (if j < 641 then ⟨0,-15604208666,-25642657148,0,0,0,3205263158,0,0,[],[]⟩
 else (if j < 644 then ⟨31151583434,-13784439070,0,0,402069199,0,0,0,0,[],[⟨1,2,122,575471222⟩]⟩
 else ⟨0,-11941447325,-24714428117,0,0,0,3205263158,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨31661148582,-9629921690,0,0,0,0,0,0,0,[],[⟨2,1,286,472526952⟩]⟩
 else ⟨0,-8582068896,-23786199085,0,0,0,3205263158,0,0,[],[]⟩)
 else (if j < 652 then ⟨25860929864,-8298036233,0,0,0,343505858,0,0,0,[],[⟨2,1,286,519750090⟩]⟩
 else (if j < 653 then ⟨0,-6165762528,-22857970053,0,0,0,3205263158,0,0,[],[]⟩
 else ⟨27607488112,-6322233030,0,0,0,319226747,0,0,0,[],[⟨2,1,286,630665755⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-4223784839,-21929741022,0,0,0,3205263158,0,0,[],[]⟩
 else ⟨22320682110,-3236470385,0,0,0,464114516,0,0,0,[],[⟨2,1,286,453476836⟩]⟩)
 else (if j < 661 then ⟨0,-3295555808,-21001511990,0,0,0,3205263158,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-996731210,0,0,0,464114516,0,0,0,[],[⟨2,1,286,401608268⟩]⟩
 else ⟨29013268840,-18715596553,0,0,0,0,0,0,0,[],[⟨1,2,156,790713713⟩,⟨1,1,162,1008686288⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨31465414809,-15838393089,0,0,0,0,0,0,0,[],[⟨1,2,156,1411805886⟩,⟨1,1,162,567993250⟩]⟩
 else ⟨29649097748,-11878794817,0,0,0,0,0,0,0,[],[⟨1,1,162,1979799136⟩]⟩)
 else (if j < 717 then ⟨22283139606,-6322233030,0,0,0,340713883,0,0,0,[],[⟨1,1,162,1239844375⟩]⟩
 else (if j < 721 then ⟨18263667222,-5518906877,0,0,1192258233,464114516,0,0,0,[],[]⟩
 else ⟨0,-4188808417,0,0,1125240803,464114516,0,0,0,[],[⟨1,1,162,76985383⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨23005205043,-23272304573,0,0,0,0,0,0,0,[],[⟨1,2,186,2327230457⟩]⟩
 else (if j < 769 then ⟨22678386525,-23546069883,0,93393105,0,0,0,0,0,[],[⟨1,2,186,2581181811⟩]⟩
 else ⟨24861663106,-16605004414,0,0,0,0,0,0,0,[],[⟨1,2,186,2327230457⟩]⟩))
 else (if j < 777 then ⟨22671037900,-13444108958,0,14389471,0,0,0,0,0,[],[⟨1,2,186,2308932849⟩]⟩
 else (if j < 781 then ⟨19945470645,-7478439950,0,0,0,0,0,0,0,[],[⟨1,2,186,1901314383⟩]⟩
 else ⟨0,-4188808417,0,0,0,11323685,0,0,0,[],[⟨1,2,186,1655017017⟩]⟩))))))))

def p35_e54 : Book := ⟨35,true,false,-97193341975,-377631362183,6779199180,27507780238,47061534752,4038963019942,464114516,457894737,⟨96,20,14,0,0,3,1,0⟩,p35_e54Rates⟩
def p35_e54Root : AcrossRates := ⟨0,60528564,-16498689817,17225032586,-605285641,1936914051,4,82⟩

theorem p35_e54_upper : weightedUpper p35_e54 = -176192264467 := by decide +kernel

theorem p35_e54_private : PrivOK p35_e54 := by
  have a : groups.all (fun p => (p35_e54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_e54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_e54Test0 : p35_e54Keys0.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_e54Test2 : p35_e54Keys2.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_e54Test4 : p35_e54Keys4.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_e54Test6 : p35_e54Keys6.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_e54Test8 : p35_e54Keys8.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_e54Test10 : p35_e54Keys10.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_e54Test12 : p35_e54Keys12.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_e54Test14 : p35_e54Keys14.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_e54Test16 : p35_e54Keys16.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_e54Test18 : p35_e54Keys18.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_e54Test20 : p35_e54Keys20.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_e54Test22 : p35_e54Keys22.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_e54Test24 : p35_e54Keys24.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_e54Test26 : p35_e54Keys26.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_e54Test28 : p35_e54Keys28.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_e54Test30 : p35_e54Keys30.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_e54Test32 : p35_e54Keys32.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_e54Test34 : p35_e54Keys34.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_e54Test36 : p35_e54Keys36.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_e54Test38 : p35_e54Keys38.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_e54Test40 : p35_e54Keys40.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_e54Test42 : p35_e54Keys42.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_e54Test44 : p35_e54Keys44.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_e54Test46 : p35_e54Keys46.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_e54Test48 : p35_e54Keys48.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_e54Test50 : p35_e54Keys50.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_e54Test52 : p35_e54Keys52.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_e54Test54 : p35_e54Keys54.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_e54Test56 : p35_e54Keys56.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_e54Test58 : p35_e54Keys58.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_e54Test60 : p35_e54Keys60.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_e54Test62 : p35_e54Keys62.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_e54Test64 : p35_e54Keys64.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_e54Test66 : p35_e54Keys66.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_e54Test68 : p35_e54Keys68.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_e54Test70 : p35_e54Keys70.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_e54Test72 : p35_e54Keys72.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_e54Test74 : p35_e54Keys74.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_e54Test76 : p35_e54Keys76.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_e54Test78 : p35_e54Keys78.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_e54Test80 : p35_e54Keys80.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_e54Test82 : p35_e54Keys82.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_e54Test84 : p35_e54Keys84.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_e54Test86 : p35_e54Keys86.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_e54Test88 : p35_e54Keys88.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_e54Test90 : p35_e54Keys90.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_e54Test92 : p35_e54Keys92.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_e54Test94 : p35_e54Keys94.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_e54Test96 : p35_e54Keys96.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_e54Test98 : p35_e54Keys98.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_e54Test100 : p35_e54Keys100.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_e54Test102 : p35_e54Keys102.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_e54Test104 : p35_e54Keys104.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_e54Test106 : p35_e54Keys106.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_e54Test108 : p35_e54Keys108.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_e54Test110 : p35_e54Keys110.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_e54Test112 : p35_e54Keys112.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_e54Test114 : p35_e54Keys114.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_e54Test116 : p35_e54Keys116.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_e54Test118 : p35_e54Keys118.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_e54Test120 : p35_e54Keys120.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_e54Test122 : p35_e54Keys122.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_e54Test124 : p35_e54Keys124.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_e54Test126 : p35_e54Keys126.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_e54Test128 : p35_e54Keys128.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_e54Test130 : p35_e54Keys130.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_e54Test132 : p35_e54Keys132.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_e54Test134 : p35_e54Keys134.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_e54Test136 : p35_e54Keys136.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_e54Test138 : p35_e54Keys138.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_e54Test140 : p35_e54Keys140.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_e54Test142 : p35_e54Keys142.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_e54Test144 : p35_e54Keys144.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_e54Test146 : p35_e54Keys146.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_e54Test148 : p35_e54Keys148.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_e54Test150 : p35_e54Keys150.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_e54Test152 : p35_e54Keys152.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_e54Test154 : p35_e54Keys154.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_e54Test156 : p35_e54Keys156.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_e54Test158 : p35_e54Keys158.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel
private def p35_e54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_e54Test160 : p35_e54Keys160.all (acrossTest p35_e54 p35_e54Root) = true := by decide +kernel

theorem p35_e54_checked : AcrossChecked p35_e54 p35_e54Root := by
  apply across_of_test
  rw [show groups = p35_e54Keys0 ++ p35_e54Keys2 ++ p35_e54Keys4 ++ p35_e54Keys6 ++ p35_e54Keys8 ++ p35_e54Keys10 ++ p35_e54Keys12 ++ p35_e54Keys14 ++ p35_e54Keys16 ++ p35_e54Keys18 ++ p35_e54Keys20 ++ p35_e54Keys22 ++ p35_e54Keys24 ++ p35_e54Keys26 ++ p35_e54Keys28 ++ p35_e54Keys30 ++ p35_e54Keys32 ++ p35_e54Keys34 ++ p35_e54Keys36 ++ p35_e54Keys38 ++ p35_e54Keys40 ++ p35_e54Keys42 ++ p35_e54Keys44 ++ p35_e54Keys46 ++ p35_e54Keys48 ++ p35_e54Keys50 ++ p35_e54Keys52 ++ p35_e54Keys54 ++ p35_e54Keys56 ++ p35_e54Keys58 ++ p35_e54Keys60 ++ p35_e54Keys62 ++ p35_e54Keys64 ++ p35_e54Keys66 ++ p35_e54Keys68 ++ p35_e54Keys70 ++ p35_e54Keys72 ++ p35_e54Keys74 ++ p35_e54Keys76 ++ p35_e54Keys78 ++ p35_e54Keys80 ++ p35_e54Keys82 ++ p35_e54Keys84 ++ p35_e54Keys86 ++ p35_e54Keys88 ++ p35_e54Keys90 ++ p35_e54Keys92 ++ p35_e54Keys94 ++ p35_e54Keys96 ++ p35_e54Keys98 ++ p35_e54Keys100 ++ p35_e54Keys102 ++ p35_e54Keys104 ++ p35_e54Keys106 ++ p35_e54Keys108 ++ p35_e54Keys110 ++ p35_e54Keys112 ++ p35_e54Keys114 ++ p35_e54Keys116 ++ p35_e54Keys118 ++ p35_e54Keys120 ++ p35_e54Keys122 ++ p35_e54Keys124 ++ p35_e54Keys126 ++ p35_e54Keys128 ++ p35_e54Keys130 ++ p35_e54Keys132 ++ p35_e54Keys134 ++ p35_e54Keys136 ++ p35_e54Keys138 ++ p35_e54Keys140 ++ p35_e54Keys142 ++ p35_e54Keys144 ++ p35_e54Keys146 ++ p35_e54Keys148 ++ p35_e54Keys150 ++ p35_e54Keys152 ++ p35_e54Keys154 ++ p35_e54Keys156 ++ p35_e54Keys158 ++ p35_e54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_e54Test0, p35_e54Test2, p35_e54Test4, p35_e54Test6, p35_e54Test8, p35_e54Test10, p35_e54Test12, p35_e54Test14, p35_e54Test16, p35_e54Test18, p35_e54Test20, p35_e54Test22, p35_e54Test24, p35_e54Test26, p35_e54Test28, p35_e54Test30, p35_e54Test32, p35_e54Test34, p35_e54Test36, p35_e54Test38, p35_e54Test40, p35_e54Test42, p35_e54Test44, p35_e54Test46, p35_e54Test48, p35_e54Test50, p35_e54Test52, p35_e54Test54, p35_e54Test56, p35_e54Test58, p35_e54Test60, p35_e54Test62, p35_e54Test64, p35_e54Test66, p35_e54Test68, p35_e54Test70, p35_e54Test72, p35_e54Test74, p35_e54Test76, p35_e54Test78, p35_e54Test80, p35_e54Test82, p35_e54Test84, p35_e54Test86, p35_e54Test88, p35_e54Test90, p35_e54Test92, p35_e54Test94, p35_e54Test96, p35_e54Test98, p35_e54Test100, p35_e54Test102, p35_e54Test104, p35_e54Test106, p35_e54Test108, p35_e54Test110, p35_e54Test112, p35_e54Test114, p35_e54Test116, p35_e54Test118, p35_e54Test120, p35_e54Test122, p35_e54Test124, p35_e54Test126, p35_e54Test128, p35_e54Test130, p35_e54Test132, p35_e54Test134, p35_e54Test136, p35_e54Test138, p35_e54Test140, p35_e54Test142, p35_e54Test144, p35_e54Test146, p35_e54Test148, p35_e54Test150, p35_e54Test152, p35_e54Test154, p35_e54Test156, p35_e54Test158, p35_e54Test160]

end Erdos151.Order67.Master
