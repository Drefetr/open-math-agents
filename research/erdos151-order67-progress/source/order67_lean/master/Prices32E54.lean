import order67_lean.master.MiddleRows

/-! Integer prices for H = 32, with 54 ≤ E ≤ 88. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p32_e54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-1505447075,0,604118721,0,1652868820,0,0,[(9,3374890)],[]⟩
 else ⟨0,0,0,0,2235125746,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,903761606,749107214,0,1652868820,0,1416744703,[(10,2194066139)],[]⟩
 else (if j < 57 then ⟨-568897280,0,-4978247748,142224320,604118721,0,1652868820,0,0,[(1,123306895)],[]⟩
 else ⟨-191368899181,0,0,0,604118721,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-15030329316,0,-3305737640,903761606,604118721,0,1652868820,0,0,[],[]⟩
 else ⟨0,-78929622662,0,0,1129083811,0,1652868820,0,0,[(11,35707129)],[]⟩)
 else (if j < 62 then ⟨0,-193785374064,0,0,604118721,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-48228551680,-1855852710,927926355,724942465,0,1653078948,0,1416744703,[],[]⟩
 else ⟨-1661999131,0,-6015045191,23294502,604118721,0,1652868820,0,139767014,[(11,83098746)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-86984449590,0,0,0,604118721,0,0,0,0,[],[]⟩
 else ⟨-7492512355,0,-6611475280,752108655,604118721,0,1652868820,0,0,[],[]⟩)
 else (if j < 117 then ⟨-911299739,-87983197651,-3438009605,167246587,1096108345,0,1683168230,0,0,[(7,3254395)],[]⟩
 else (if j < 118 then ⟨-142224320,-176243149744,0,71112160,604118721,0,0,0,0,[],[]⟩
 else ⟨-6996737881,-60351509039,-5161590350,927926355,604118721,0,1652868820,0,1295920959,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-48317300093,0,0,1013079375,0,1652868820,0,0,[(7,22967079)],[]⟩
 else ⟨0,-89400924473,0,0,604118721,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-47560293981,-3872803746,968200936,658564494,0,1652868820,0,1390641313,[],[]⟩
 else (if j < 169 then ⟨-4349432154,0,-7501795173,103656081,663288398,0,1943010090,0,0,[],[]⟩
 else ⟨-52189633060,0,0,0,604118721,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-8819225058,0,-9917212920,662380194,604118721,0,1652868820,0,0,[],[]⟩
 else ⟨-3103325217,-80562505103,-5835285988,185682223,1180298162,0,1824824326,0,0,[(7,90301695)],[]⟩)
 else (if j < 174 then ⟨-1949903301,-155085567461,0,0,604118721,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-9041278273,-74682028737,-8467327990,927926355,604118721,0,1652868820,0,0,[],[]⟩
 else ⟨-797165586,-54798526230,-3163152294,135201778,1047791576,0,1652868820,0,0,[(10,3582762)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-142224320,-80629812313,0,0,604118721,0,0,0,0,[],[]⟩
 else ⟨-7347789318,-53993653591,-7069649839,954029745,604118721,0,1652868820,0,1322024348,[],[]⟩)
 else (if j < 181 then ⟨0,-40390993407,0,0,1053888540,0,1652868820,0,0,[(6,40397980)],[]⟩
 else (if j < 182 then ⟨0,-54606107943,0,0,604118721,0,0,0,0,[],[]⟩
 else ⟨0,-47745256703,-6292500595,1048750099,604118721,0,1652868820,0,1416744703,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-7036865178,0,-11158164138,184017660,604118721,0,1715028871,0,0,[],[]⟩
 else ⟨-34792224795,0,0,0,604118721,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-9768598149,0,-13222950559,525484282,604118721,0,1652868820,0,0,[],[]⟩
 else (if j < 229 then ⟨-6170942443,-79305131073,-10006778132,310903919,1076379732,0,1652868820,0,1151159534,[(11,37126603)],[]⟩
 else ⟨-4476613167,-128155534564,0,0,604118721,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-10892500674,-92656877698,-11724736132,903761606,604118721,0,1652868820,0,0,[],[]⟩
 else ⟨-4592916837,-43853207281,-6675019402,185682223,1297390404,0,1801539623,0,0,[(1,500608382)],[]⟩)
 else (if j < 234 then ⟨-2284396476,-69716527997,0,0,604118721,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-8211229666,-53350811428,-10226521705,806392239,604118721,0,1652868820,0,0,[],[]⟩
 else ⟨-2464839865,-40110631786,-6332190129,323220115,1076379732,0,1964234687,0,0,[(4,251455432)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-284448640,-48711291730,0,0,604118721,0,0,0,0,[],[]⟩
 else ⟨-7167816987,-50244081937,-8844953387,913755163,604118721,0,1683002065,0,1281749767,[],[]⟩)
 else (if j < 241 then ⟨0,-33339891458,0,0,1013079375,0,1734878334,0,0,[(6,26794925)],[]⟩
 else (if j < 242 then ⟨0,-37208699678,0,0,604118721,0,0,0,0,[],[]⟩
 else ⟨0,-47745256703,-8390000794,1048750099,604118721,0,1652868820,0,1416744703,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-12100042777,0,-18627029906,561347311,730147364,0,1962905566,0,0,[],[]⟩
 else ⟨-24353779836,0,0,0,604118721,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-9195953137,-55607466925,-13993596876,436125615,951158036,0,1952893033,0,1151159534,[],[]⟩
 else (if j < 288 then ⟨-7003323032,-96172081935,0,0,604118721,0,0,0,0,[],[]⟩
 else ⟨-6801212813,-47976840016,-9543468924,290614155,1063102608,0,1827283033,0,1117592646,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-4811106341,-56084264961,0,0,604118721,0,0,0,0,[],[]⟩
 else ⟨-3387773857,-41083348335,-5661454375,185682223,951158036,0,1652868820,0,900716142,[],[]⟩)
 else (if j < 294 then ⟨-11093888666,-35610182166,0,0,604118721,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-9325726913,-56024561977,-12179033410,927926355,604118721,0,1922413183,0,1295920959,[],[]⟩
 else ⟨-568897280,-33816255728,-2613437672,71112160,951158036,0,1670408919,0,426672960,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-10868925340,-30141468343,0,0,604118721,0,0,0,0,[],[]⟩
 else ⟨-6940115864,-49552995794,-10608324736,867514483,685670927,0,1652868820,0,1317061293,[],[]⟩)
 else (if j < 301 then ⟨0,-28716054648,-203762449,0,921946375,0,1652868820,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-26770254719,0,0,604118721,0,0,0,0,[],[]⟩
 else ⟨0,-44362191867,-9037616062,807102611,845766209,0,1652868820,0,1416744703,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨3389446364,0,-16264996671,805155625,847713195,604118721,3920789867,0,0,[],[]⟩
 else ⟨-11227608216,0,0,236124117,0,604118721,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5683545029,-37043656612,-13445112905,748879886,903988934,604118721,3470619402,0,0,[(3,126981364)],[]⟩
 else (if j < 344 then ⟨9785591176,-118710080061,0,236124117,0,604118721,0,0,0,[],[]⟩
 else ⟨7278534521,-42940226173,-11662796483,779992793,872876027,604118721,2412797187,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨11629483927,-59358267385,0,236124117,0,604118721,0,0,0,[],[]⟩
 else ⟨9347747307,-32138458022,-9333678151,751827788,836587973,604118721,2524546463,0,0,[],[]⟩)
 else (if j < 352 then ⟨13473376678,-38345067993,0,236124117,0,604118721,0,0,0,[],[]⟩
 else (if j < 353 then ⟨15491773578,-18840339281,-2056195178,214311098,836587973,604118721,1721272522,0,0,[],[]⟩
 else ⟨15317269429,-26916521921,0,236124117,0,604118721,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨19050155116,-12192096391,1865389200,0,867548643,604118721,1652868820,0,0,[],[]⟩
 else ⟨17161162179,-19321837178,0,236124117,0,604118721,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-9458547433,3891547951,0,836587973,604118721,1652868820,0,0,[(2,256620536),(10,135803775)],[]⟩
 else (if j < 392 then ⟨0,-13644083099,0,236124117,0,604118721,0,0,0,[],[]⟩
 else ⟨9550174739,0,-24817790436,1012815426,640053394,0,4340568984,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨2063591928,0,0,236124117,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨2736056329,-75275552870,-17987497437,886829379,766039441,604118721,1652868820,0,0,[(1,129533288)],[]⟩
 else ⟨7941698426,-103282818661,0,236124117,0,604118721,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨6233805309,-43958058227,-13541347211,680097351,972771469,604118721,2301894807,0,0,[(2,299915185)],[]⟩
 else (if j < 404 then ⟨9785591176,-53488529436,0,236124117,0,604118721,0,0,0,[],[]⟩
 else ⟨9189703149,-30646579335,-10859139450,541096714,1111772106,604118721,2873564089,0,0,[(2,112963203),(4,117810740)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨11629483927,-35661171194,0,236124117,0,604118721,0,0,0,[],[]⟩
 else ⟨10895732507,-28607964831,-8801865931,558329638,1094539181,604118721,2118299119,0,0,[(6,28262353)],[]⟩)
 else (if j < 412 then ⟨13473376678,-25825545697,0,236124117,0,604118721,0,0,0,[],[]⟩
 else (if j < 413 then ⟨16289701861,-17856655816,-2909732393,114570063,1206483753,604118721,1708281090,0,0,[(10,170878930)],[]⟩
 else ⟨15317269429,-19186613299,0,236124117,0,604118721,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨19050155116,-13017469614,138284311,0,1206483753,604118721,1865416688,0,0,[(10,173103974)],[]⟩
 else ⟨17161162179,-14146027450,0,236124117,0,604118721,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-8509971184,3347076043,0,879864838,604118721,1986855133,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-10018782486,0,236124117,0,604118721,0,0,0,[],[]⟩
 else ⟨12211919339,-37215907083,-20609272303,680097351,972771469,0,5065983455,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨15763705207,-84167771760,0,236124117,0,0,0,0,0,[],[]⟩
 else ⟨12943807000,-36822016916,-19775734454,819097987,833770833,0,3059396335,0,0,[],[]⟩)
 else (if j < 460 then ⟨7941698426,-45774898736,0,236124117,0,604118721,0,0,0,[],[]⟩
 else (if j < 461 then ⟨10383010847,-30579267165,-14227007838,541096714,1111772106,414293693,2812435109,0,0,[],[]⟩
 else ⟨9785591176,-31748012561,0,236124117,0,604118721,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨11319162950,-25607430060,-10422681239,274914239,1360561717,604118721,2555737834,0,0,[(11,61049085)],[]⟩
 else ⟨11629483927,-23812623098,0,236124117,0,604118721,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨13564229950,-22499888962,-8252590642,224767458,1389773378,604118721,2268092146,0,0,[(10,95722417)],[]⟩
 else (if j < 472 then ⟨13473376678,-18313832320,0,236124117,0,604118721,0,0,0,[],[]⟩
 else ⟨16739961188,-16797777767,-5127253929,58287647,1418985039,604118721,2233014213,0,0,[(10,115059499)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨15317269429,-14033340885,0,236124117,0,604118721,0,0,0,[],[]⟩
 else ⟨18558795523,-12362322285,-447754583,61419949,1093932275,604118721,2447719708,0,0,[(10,87013982)],[]⟩)
 else (if j < 480 then ⟨17161162179,-10449020502,0,236124117,0,604118721,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-9294858403,2392035082,5587491,1011815239,604118721,2098310409,0,0,[(2,500509869)],[]⟩
 else ⟨0,-4584379680,0,0,236124117,604118721,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-18486862594,-11712231622,0,0,0,1652868820,0,0,[],[]⟩
 else ⟨-2917828829,-75915635111,0,2571315872,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-15387247003,-10039055676,0,0,0,1652868820,0,0,[],[]⟩
 else (if j < 520 then ⟨19496590895,-19272396316,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-13369181227,-8365879730,0,0,0,1652868820,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨11674584113,-17926202659,0,0,0,604118721,0,0,0,[],[]⟩
 else ⟨0,-11634427389,-6692703784,0,0,0,1652868820,0,0,[],[]⟩)
 else (if j < 528 then ⟨13518476864,-13964454482,0,0,0,604118721,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-9899673550,-5019527838,0,0,0,1652868820,0,0,[],[]⟩
 else ⟨15362369615,-10708658113,0,0,0,604118721,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-8164919712,-3346351892,0,0,0,1652868820,0,0,[],[]⟩
 else ⟨17206262366,-7856262779,0,0,0,604118721,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6430165873,-1673175946,0,0,0,1652868820,0,0,[],[]⟩
 else (if j < 540 then ⟨-7953565244,-1880528045,0,0,0,604118721,0,0,0,[],[]⟩
 else ⟨0,-4098067653,0,0,0,0,1652868820,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-2823807165,0,0,0,604118721,0,0,0,[],[]⟩
 else ⟨5263962127,-51370262244,0,1548592002,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-14179009562,-10212297907,0,0,0,1652868820,0,0,[],[]⟩
 else (if j < 580 then ⟨19496590895,-10554297237,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-12231771770,-8714083480,0,0,0,1652868820,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨16258950616,-10141014179,0,0,303058826,317595814,0,0,0,[],[]⟩
 else ⟨0,-10497017932,-7215869052,0,0,0,1652868820,0,0,[],[]⟩)
 else (if j < 588 then ⟨17577797550,-7566831423,0,0,266715363,350411178,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-8762264093,-5717654625,0,0,0,1652868820,0,0,[],[]⟩
 else ⟨15979888875,-6676764866,0,0,233683587,523569558,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7027510255,-4219440197,0,0,0,1652868820,0,0,[],[]⟩
 else ⟨16099210855,-4396493976,0,0,44933213,578015331,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-5292756416,-2721225770,0,0,0,1652868820,0,0,[],[]⟩
 else (if j < 600 then ⟨16785380503,-2687018901,0,0,0,604118721,0,0,0,[],[]⟩
 else ⟨0,-2960658196,-1223011342,0,0,0,1652868820,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-3124575967,0,0,535787380,604118721,0,0,0,[],[]⟩
 else ⟨21336015635,-19832796434,0,0,0,0,0,0,0,[],[⟨2,1,286,773208266⟩]⟩)
 else (if j < 641 then ⟨0,-11094362313,-10521606692,0,0,0,1652868820,0,0,[],[]⟩
 else (if j < 644 then ⟨22641385234,-16042715847,0,0,6501339,0,0,0,0,[],[⟨3,1,435,532590082⟩]⟩
 else ⟨0,-9359608474,-9023392265,0,0,0,1652868820,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨24855448975,-9119501761,0,0,0,0,0,0,0,[],[⟨2,1,286,569968860⟩]⟩
 else ⟨0,-7624854636,-7525177837,0,0,0,1652868820,0,0,[],[]⟩)
 else (if j < 652 then ⟨13075133920,-6839626321,0,0,0,604118721,0,0,0,[],[⟨2,1,286,267909500⟩]⟩
 else (if j < 653 then ⟨0,-5890100797,-6026963410,0,0,0,1652868820,0,0,[],[]⟩
 else ⟨14898176475,-8043396309,0,0,0,604118721,0,0,0,[],[⟨2,1,286,472844537⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-4155346959,-4528748982,0,0,0,1652868820,0,0,[],[]⟩
 else ⟨15714797845,-4910467739,0,0,0,604118721,0,0,0,[],[⟨2,1,286,342305847⟩]⟩)
 else (if j < 661 then ⟨0,-1823248739,-3030534555,0,0,0,1652868820,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-2219973143,0,0,0,604118721,0,0,0,[],[⟨2,1,286,230201905⟩]⟩
 else ⟨22971988799,-16042715847,0,0,0,0,0,0,0,[],[⟨1,2,156,1013416873⟩,⟨1,1,162,590854711⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨23834229091,-15434362130,0,0,0,0,0,0,0,[],[⟨1,1,162,1864290530⟩]⟩
 else ⟨24919285486,-14268968154,0,0,737102525,0,0,0,0,[],[⟨1,1,162,1331502924⟩]⟩)
 else (if j < 717 then ⟨15552961297,-6821112473,0,0,0,491248064,0,0,0,[],[⟨1,1,162,956702746⟩]⟩
 else (if j < 721 then ⟨12590380106,-4192979980,0,0,624821047,604118721,0,0,0,[],[]⟩
 else ⟨0,-1555735311,0,0,405050658,604118721,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨16064999474,-29161206155,0,166319332,0,0,0,0,0,[],[⟨1,2,186,2516954218⟩]⟩
 else (if j < 769 then ⟨18609725487,-23774203519,0,0,0,0,0,0,0,[],[⟨1,2,186,2602972308⟩]⟩
 else ⟨20897621286,-19685202410,0,46240680,0,0,0,0,0,[],[⟨1,2,186,2361208883⟩]⟩))
 else (if j < 777 then ⟨23455963619,-11344244499,0,0,0,0,0,0,0,[],[⟨1,2,186,1824878478⟩]⟩
 else (if j < 781 then ⟨24085038525,-2110859447,0,0,0,27321602,0,0,0,[],[⟨1,2,186,1028108122⟩]⟩
 else ⟨0,145774206,0,0,0,568704729,0,0,0,[],[⟨1,2,186,298672191⟩]⟩))))))))

def p32_e54 : Book := ⟨32,true,false,-97437643582,-286096095435,0,35796453320,4371428571,1513865622141,604118721,236124117,⟨73,23,7,0,0,2,0,30⟩,p32_e54Rates⟩
def p32_e54Root : RootRates := ⟨0,0,88⟩

theorem p32_e54_upper : weightedUpper p32_e54 = -5697669187 := by decide +kernel

theorem p32_e54_private : PrivOK p32_e54 := by
  have a : groups.all (fun p => (p32_e54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p32_e54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p32_e54Test0 : p32_e54Keys0.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p32_e54Test2 : p32_e54Keys2.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p32_e54Test4 : p32_e54Keys4.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p32_e54Test6 : p32_e54Keys6.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p32_e54Test8 : p32_e54Keys8.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p32_e54Test10 : p32_e54Keys10.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p32_e54Test12 : p32_e54Keys12.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p32_e54Test14 : p32_e54Keys14.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p32_e54Test16 : p32_e54Keys16.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p32_e54Test18 : p32_e54Keys18.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p32_e54Test20 : p32_e54Keys20.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p32_e54Test22 : p32_e54Keys22.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p32_e54Test24 : p32_e54Keys24.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p32_e54Test26 : p32_e54Keys26.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p32_e54Test28 : p32_e54Keys28.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p32_e54Test30 : p32_e54Keys30.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p32_e54Test32 : p32_e54Keys32.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p32_e54Test34 : p32_e54Keys34.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p32_e54Test36 : p32_e54Keys36.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p32_e54Test38 : p32_e54Keys38.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p32_e54Test40 : p32_e54Keys40.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p32_e54Test42 : p32_e54Keys42.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p32_e54Test44 : p32_e54Keys44.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p32_e54Test46 : p32_e54Keys46.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p32_e54Test48 : p32_e54Keys48.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p32_e54Test50 : p32_e54Keys50.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p32_e54Test52 : p32_e54Keys52.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p32_e54Test54 : p32_e54Keys54.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p32_e54Test56 : p32_e54Keys56.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p32_e54Test58 : p32_e54Keys58.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p32_e54Test60 : p32_e54Keys60.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p32_e54Test62 : p32_e54Keys62.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p32_e54Test64 : p32_e54Keys64.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p32_e54Test66 : p32_e54Keys66.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p32_e54Test68 : p32_e54Keys68.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p32_e54Test70 : p32_e54Keys70.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p32_e54Test72 : p32_e54Keys72.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p32_e54Test74 : p32_e54Keys74.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p32_e54Test76 : p32_e54Keys76.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p32_e54Test78 : p32_e54Keys78.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p32_e54Test80 : p32_e54Keys80.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p32_e54Test82 : p32_e54Keys82.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p32_e54Test84 : p32_e54Keys84.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p32_e54Test86 : p32_e54Keys86.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p32_e54Test88 : p32_e54Keys88.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p32_e54Test90 : p32_e54Keys90.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p32_e54Test92 : p32_e54Keys92.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p32_e54Test94 : p32_e54Keys94.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p32_e54Test96 : p32_e54Keys96.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p32_e54Test98 : p32_e54Keys98.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p32_e54Test100 : p32_e54Keys100.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p32_e54Test102 : p32_e54Keys102.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p32_e54Test104 : p32_e54Keys104.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p32_e54Test106 : p32_e54Keys106.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p32_e54Test108 : p32_e54Keys108.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p32_e54Test110 : p32_e54Keys110.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p32_e54Test112 : p32_e54Keys112.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p32_e54Test114 : p32_e54Keys114.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p32_e54Test116 : p32_e54Keys116.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p32_e54Test118 : p32_e54Keys118.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p32_e54Test120 : p32_e54Keys120.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p32_e54Test122 : p32_e54Keys122.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p32_e54Test124 : p32_e54Keys124.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p32_e54Test126 : p32_e54Keys126.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p32_e54Test128 : p32_e54Keys128.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p32_e54Test130 : p32_e54Keys130.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p32_e54Test132 : p32_e54Keys132.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p32_e54Test134 : p32_e54Keys134.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p32_e54Test136 : p32_e54Keys136.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p32_e54Test138 : p32_e54Keys138.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p32_e54Test140 : p32_e54Keys140.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p32_e54Test142 : p32_e54Keys142.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p32_e54Test144 : p32_e54Keys144.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p32_e54Test146 : p32_e54Keys146.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p32_e54Test148 : p32_e54Keys148.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p32_e54Test150 : p32_e54Keys150.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p32_e54Test152 : p32_e54Keys152.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p32_e54Test154 : p32_e54Keys154.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p32_e54Test156 : p32_e54Keys156.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p32_e54Test158 : p32_e54Keys158.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel
private def p32_e54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p32_e54Test160 : p32_e54Keys160.all (middleTest p32_e54 p32_e54Root) = true := by decide +kernel

theorem p32_e54_checked : MiddleChecked p32_e54 p32_e54Root := by
  apply middle_of_test
  rw [show groups = p32_e54Keys0 ++ p32_e54Keys2 ++ p32_e54Keys4 ++ p32_e54Keys6 ++ p32_e54Keys8 ++ p32_e54Keys10 ++ p32_e54Keys12 ++ p32_e54Keys14 ++ p32_e54Keys16 ++ p32_e54Keys18 ++ p32_e54Keys20 ++ p32_e54Keys22 ++ p32_e54Keys24 ++ p32_e54Keys26 ++ p32_e54Keys28 ++ p32_e54Keys30 ++ p32_e54Keys32 ++ p32_e54Keys34 ++ p32_e54Keys36 ++ p32_e54Keys38 ++ p32_e54Keys40 ++ p32_e54Keys42 ++ p32_e54Keys44 ++ p32_e54Keys46 ++ p32_e54Keys48 ++ p32_e54Keys50 ++ p32_e54Keys52 ++ p32_e54Keys54 ++ p32_e54Keys56 ++ p32_e54Keys58 ++ p32_e54Keys60 ++ p32_e54Keys62 ++ p32_e54Keys64 ++ p32_e54Keys66 ++ p32_e54Keys68 ++ p32_e54Keys70 ++ p32_e54Keys72 ++ p32_e54Keys74 ++ p32_e54Keys76 ++ p32_e54Keys78 ++ p32_e54Keys80 ++ p32_e54Keys82 ++ p32_e54Keys84 ++ p32_e54Keys86 ++ p32_e54Keys88 ++ p32_e54Keys90 ++ p32_e54Keys92 ++ p32_e54Keys94 ++ p32_e54Keys96 ++ p32_e54Keys98 ++ p32_e54Keys100 ++ p32_e54Keys102 ++ p32_e54Keys104 ++ p32_e54Keys106 ++ p32_e54Keys108 ++ p32_e54Keys110 ++ p32_e54Keys112 ++ p32_e54Keys114 ++ p32_e54Keys116 ++ p32_e54Keys118 ++ p32_e54Keys120 ++ p32_e54Keys122 ++ p32_e54Keys124 ++ p32_e54Keys126 ++ p32_e54Keys128 ++ p32_e54Keys130 ++ p32_e54Keys132 ++ p32_e54Keys134 ++ p32_e54Keys136 ++ p32_e54Keys138 ++ p32_e54Keys140 ++ p32_e54Keys142 ++ p32_e54Keys144 ++ p32_e54Keys146 ++ p32_e54Keys148 ++ p32_e54Keys150 ++ p32_e54Keys152 ++ p32_e54Keys154 ++ p32_e54Keys156 ++ p32_e54Keys158 ++ p32_e54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p32_e54Test0, p32_e54Test2, p32_e54Test4, p32_e54Test6, p32_e54Test8, p32_e54Test10, p32_e54Test12, p32_e54Test14, p32_e54Test16, p32_e54Test18, p32_e54Test20, p32_e54Test22, p32_e54Test24, p32_e54Test26, p32_e54Test28, p32_e54Test30, p32_e54Test32, p32_e54Test34, p32_e54Test36, p32_e54Test38, p32_e54Test40, p32_e54Test42, p32_e54Test44, p32_e54Test46, p32_e54Test48, p32_e54Test50, p32_e54Test52, p32_e54Test54, p32_e54Test56, p32_e54Test58, p32_e54Test60, p32_e54Test62, p32_e54Test64, p32_e54Test66, p32_e54Test68, p32_e54Test70, p32_e54Test72, p32_e54Test74, p32_e54Test76, p32_e54Test78, p32_e54Test80, p32_e54Test82, p32_e54Test84, p32_e54Test86, p32_e54Test88, p32_e54Test90, p32_e54Test92, p32_e54Test94, p32_e54Test96, p32_e54Test98, p32_e54Test100, p32_e54Test102, p32_e54Test104, p32_e54Test106, p32_e54Test108, p32_e54Test110, p32_e54Test112, p32_e54Test114, p32_e54Test116, p32_e54Test118, p32_e54Test120, p32_e54Test122, p32_e54Test124, p32_e54Test126, p32_e54Test128, p32_e54Test130, p32_e54Test132, p32_e54Test134, p32_e54Test136, p32_e54Test138, p32_e54Test140, p32_e54Test142, p32_e54Test144, p32_e54Test146, p32_e54Test148, p32_e54Test150, p32_e54Test152, p32_e54Test154, p32_e54Test156, p32_e54Test158, p32_e54Test160]

end Erdos151.Order67.Master
