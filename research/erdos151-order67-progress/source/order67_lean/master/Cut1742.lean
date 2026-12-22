import order67_lean.master.CutPrice

/-! Width price for H = 34 at 26 ≤ E ≤ 30 and D ≥ E + 8. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

def b1742Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,151815164,0,151815164,0,0,[(8,28530556),(9,643831103)],[]⟩
 else ⟨0,0,0,0,2067686304,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,151815164,0,151815164,60726066,0,[(10,672361658)],[]⟩
 else (if j < 57 then ⟨0,0,-303630329,0,151815164,0,239426691,0,0,[(8,584750132)],[]⟩
 else ⟨-236541085484,0,0,0,151815164,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-303630329,0,151815164,0,151815164,733087724,0,[(9,672361658)],[]⟩
 else ⟨0,-20955252300,0,0,151815164,0,824176823,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-239910486341,0,0,151815164,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-20955252300,0,0,151815164,0,151815164,0,0,[(9,701939064)],[]⟩
 else ⟨-303630329,0,-607260657,0,151815164,0,347994289,0,0,[(7,476182534)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-106261848000,0,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨-303630329,0,-607260657,0,151815164,0,151815164,1405449383,0,[(8,672361658)],[]⟩)
 else (if j < 117 then ⟨0,-23915962694,-303630329,0,151815164,0,192637690,0,0,[(7,631539133)],[]⟩
 else (if j < 118 then ⟨0,-216125444471,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨0,-23915962694,-303630329,0,151815164,0,284751819,0,0,[(8,632617510)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-20651621971,0,0,151815164,0,824176823,0,0,[],[]⟩
 else ⟨0,-109872201938,0,0,151815164,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-20651621971,0,0,151815164,0,151815164,0,0,[(8,746501579)],[]⟩
 else (if j < 169 then ⟨-607260657,0,-910890986,0,151815164,0,492751086,0,0,[(6,331425737)],[]⟩
 else ⟨-62835435506,0,0,0,151815164,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-607260657,0,-910890986,0,151815164,0,151815164,19240682012,0,[(7,3124200369)],[]⟩
 else ⟨-303630329,-27368399941,-607260657,0,151815164,0,311501720,0,0,[(6,512675102)],[]⟩)
 else (if j < 174 then ⟨-303630329,-191733141943,0,0,151815164,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-303630329,-27368399941,-607260657,0,151815164,0,470587888,0,0,[(7,530888109)],[]⟩
 else ⟨0,-23858195792,-303630329,0,151815164,0,235685266,0,0,[(7,588491557)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-98095854809,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨0,-23858195792,-303630329,0,151815164,0,255177188,0,0,[(7,679943864)],[]⟩)
 else (if j < 181 then ⟨0,-20347991643,0,0,151815164,0,151815164,0,0,[(7,712343934)],[]⟩
 else (if j < 182 then ⟨0,-66686742523,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨0,-20347991643,0,0,151815164,0,151815164,0,0,[(7,803796241)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-910890986,0,-1214521314,0,151815164,0,824176823,0,0,[],[]⟩
 else ⟨-41122229258,0,0,0,151815164,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-910890986,0,-1214521314,0,151815164,0,1313428373,0,0,[(8,160499656)],[]⟩
 else (if j < 229 then ⟨-607260657,-29698023550,-910890986,0,151815164,0,477911363,0,0,[(5,346265459)],[]⟩
 else ⟨-607260657,-166733578758,0,0,151815164,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-607260657,-29698023550,-910890986,0,151815164,0,830039218,0,0,[(7,338784778)],[]⟩
 else ⟨-303630329,-27310633039,-607260657,0,151815164,0,260412125,0,0,[(5,563764698)],[]⟩)
 else (if j < 234 then ⟨-303630329,-86015877352,0,0,151815164,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-303630329,-27310633039,-607260657,0,151815164,0,441757593,0,0,[(6,576498273)],[]⟩
 else ⟨0,-23800428890,-303630329,0,151815164,0,195176497,0,0,[(6,629000325)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-58913293642,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨0,-23800428890,-303630329,0,151815164,0,151815164,3226247595,0,[(6,1273402616)],[]⟩)
 else (if j < 241 then ⟨0,-20290224740,0,0,151815164,0,717960329,0,0,[(6,773494766)],[]⟩
 else (if j < 242 then ⟨0,-45214489356,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨0,-20290224740,0,0,151815164,0,154664866,0,0,[(6,880189124)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1214521314,0,-2219043857,0,151815164,0,824176823,0,0,[],[]⟩
 else ⟨-28094305510,0,0,0,151815164,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-910890986,-32027647159,-1214521314,0,151815164,0,695308829,0,0,[(3,128867993)],[]⟩
 else (if j < 288 then ⟨-910890986,-141126754916,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨-607260657,-29640256648,-910890986,0,151815164,0,455651779,0,0,[(4,368525043)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-29935269269,-29640256648,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨-303630329,-27252866137,-607260657,0,151815164,0,151815164,0,0,[(3,127850267),(4,544511392)],[]⟩)
 else (if j < 294 then ⟨-303630329,-50937424541,0,0,151815164,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-303630329,-27252866137,-607260657,0,151815164,0,343621307,1603792646,0,[(10,480555516)],[]⟩
 else ⟨0,-23742661988,-303630329,0,151815164,0,151815164,0,0,[(5,672361658)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-39442489598,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨0,-23742661988,-303630329,0,151815164,0,151815164,2721642144,0,[(10,672361658)],[]⟩)
 else (if j < 301 then ⟨0,-20232457838,0,0,151815164,0,199476387,0,0,[(5,665925847)],[]⟩
 else (if j < 302 then ⟨0,-32427518688,0,0,151815164,0,0,0,0,[],[]⟩
 else ⟨0,-20232457838,0,0,151815164,0,151815164,2753821203,0,[(10,672361658)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨11039906124,0,-12188343545,655669680,113374754,151815164,824176823,0,0,[],[]⟩
 else ⟨-6316082319,0,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨11343536453,-24861826414,-10797217022,655669680,113374754,151815164,824176823,0,0,[],[]⟩
 else (if j < 344 then ⟨15605440190,-137787355636,0,122931713,0,151815164,0,0,0,[],[]⟩
 else ⟨11384914721,-22865529392,-10821401769,688451188,135725635,151815164,542141693,0,0,[(3,282035129)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨16400797371,-63077897695,0,0,0,151815164,0,0,0,[],[]⟩
 else ⟨13446734139,-15348360134,-8759582351,468677552,355499271,151815164,151815164,0,0,[(4,757928461)],[]⟩)
 else (if j < 352 then ⟨16704427700,-37572956047,0,0,0,151815164,0,0,0,[],[]⟩
 else (if j < 353 then ⟨14328736488,-11425772381,-7877580002,396381049,427795774,151815164,608618036,0,0,[(4,895918766)],[]⟩
 else ⟨17008058029,-24668670059,0,0,0,151815164,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨16421659434,-5792630578,-5719094041,172719472,585298485,151815164,370083458,0,0,[(4,1126280287)],[]⟩
 else ⟨17311688357,-16804646335,0,0,0,151815164,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-3467174497,-5415463713,128613562,695563261,151815164,151815164,0,0,[(4,1073980649)],[]⟩
 else (if j < 392 then ⟨0,-11460753743,0,0,0,151815164,0,0,0,[],[]⟩
 else ⟨11817261285,0,-17593571141,824176823,0,0,4489324661,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-1684379073,0,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨13468948753,-27788836942,-13052831325,655669680,113374754,0,824176823,0,0,[],[]⟩
 else ⟨18714306196,-126956429829,0,0,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨12174152546,-22513935461,-9966600929,551842669,239552646,151815164,663660230,0,0,[(2,160516593)],[]⟩
 else (if j < 404 then ⟨19017936524,-56328712678,0,0,0,0,0,0,0,[],[]⟩
 else ⟨12894729092,-18480043606,-9246024384,499724392,291670924,151815164,1197803071,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨16400797371,-34523189062,0,0,0,151815164,0,0,0,[],[]⟩
 else ⟨15018108986,-11694563968,-7188207504,272255696,551921127,151815164,151815164,0,0,[(3,829067485)],[]⟩)
 else (if j < 412 then ⟨16704427700,-22745428175,0,0,0,151815164,0,0,0,[],[]⟩
 else (if j < 413 then ⟨16470876389,-7373397226,-6022724370,128613562,695563261,151815164,579882883,0,0,[(3,1046114959)],[]⟩
 else ⟨17008058029,-15435695575,0,0,0,151815164,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨16589111929,-5384342440,-5719094041,151787910,637627390,151815164,278620971,0,0,[(3,1043662367)],[]⟩
 else ⟨17311688357,-10461330399,0,0,0,151815164,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-3365144710,-5415463713,128613562,695563261,151815164,151815164,0,0,[(2,614989207),(3,584868274)],[]⟩
 else (if j < 452 then ⟨0,-6821460893,0,0,0,151815164,0,0,0,[],[]⟩
 else ⟨13165318424,-30715847470,-15154683987,655669680,0,0,3918961106,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-40270498870,-191023299353,0,7335146842,0,0,0,0,0,[],[]⟩
 else ⟨16347869136,-19961409688,-8959851641,295804632,528372190,0,3647726588,0,0,[],[]⟩)
 else (if j < 460 then ⟨18714306196,-52106217364,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨15182563959,-16476077944,-7795468161,272255696,551921127,103582937,2322013361,0,0,[(2,247542072)],[]⟩
 else ⟨19017936524,-30054329601,0,0,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨15909070519,-11467267983,-6629985027,122931713,701245109,151815164,1406162564,0,0,[(2,886933079)],[]⟩
 else ⟨15909070519,-21865667343,0,122931713,0,151815164,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨16167246060,-9174693427,-6326354699,128613562,695563261,151815164,809075079,0,0,[(2,951943168)],[]⟩
 else (if j < 472 then ⟨16704427700,-13848911451,0,0,0,151815164,0,0,0,[],[]⟩
 else ⟨16470876389,-7069766898,-6022724370,128613562,695563261,151815164,371588970,0,0,[(2,913502758)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨17008058029,-9280379252,0,0,0,151815164,0,0,0,[],[]⟩
 else ⟨16774506717,-5013498356,-5719094041,128613562,695563261,151815164,231042922,0,0,[(2,875062348)],[]⟩)
 else (if j < 480 then ⟨17311688357,-5930390444,0,0,0,151815164,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-3318741505,-5415463713,128613562,695563261,151815164,151815164,0,0,[(2,836621938)],[]⟩
 else ⟨0,-3341991256,0,0,0,151815164,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-15123732467,-7543874946,0,0,0,824176823,0,0,[],[]⟩
 else ⟨-19095368562,-127641865754,0,4688255554,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-12340679264,-7237245684,0,0,0,824176823,0,0,[],[]⟩
 else (if j < 520 then ⟨18714306196,-27557735009,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9701583386,-6933615356,0,0,0,824176823,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨19017936524,-17218329412,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-7794153205,-6629985027,0,0,0,824176823,0,0,[],[]⟩)
 else (if j < 528 then ⟨16400797371,-12053473128,0,0,0,151815164,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-5900030345,-6326354699,0,0,0,824176823,0,0,[],[]⟩
 else ⟨12228324696,-5800325340,0,0,0,151815164,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-3829579210,-6022724370,0,0,0,824176823,0,0,[],[]⟩
 else ⟨13923081547,-4105568489,0,0,0,151815164,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-2222345796,-5719094041,0,0,0,824176823,0,0,[],[]⟩
 else (if j < 540 then ⟨15617838398,-2410811638,0,0,0,151815164,0,0,0,[],[]⟩
 else ⟨0,-615112382,-5415463713,0,0,0,824176823,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-716054788,0,0,0,151815164,0,0,0,[],[]⟩
 else ⟨-38171694257,-185014800164,0,7072796265,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-12484636589,-7237245684,0,0,0,824176823,0,0,[],[]⟩
 else (if j < 580 then ⟨14236134607,-25919151356,0,559771449,0,0,0,0,0,[],[]⟩
 else ⟨0,-9701583386,-6933615356,0,0,0,824176823,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨18555801307,-9701583386,0,0,0,28883451,0,0,0,[],[]⟩
 else ⟨0,-7769226954,-6629985027,0,0,0,824176823,0,0,[],[]⟩)
 else (if j < 588 then ⟨16400797371,-7752309314,0,0,455950520,151815164,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-5875104094,-6326354699,0,0,0,824176823,0,0,[],[]⟩
 else ⟨17071895019,-5800325340,0,0,700340416,133441798,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-3675801115,-6022724370,0,0,0,824176823,0,0,[],[]⟩
 else ⟨18413270689,-3379146750,0,0,763232156,81554531,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-2068567700,-5719094041,0,0,0,824176823,0,0,[],[]⟩
 else (if j < 600 then ⟨18530907851,-1814585115,0,0,785185433,90854190,0,0,0,[],[]⟩
 else ⟨0,-461334286,-5415463713,0,0,0,824176823,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,726727659,76889048,0,0,0,[],[]⟩
 else ⟨18361878528,-27664168056,0,632040884,0,0,0,0,0,[],[⟨1,2,122,783983234⟩]⟩)
 else (if j < 641 then ⟨0,-9845540712,-6933615356,0,0,0,824176823,0,0,[],[]⟩
 else (if j < 644 then ⟨23259258947,-10046426378,0,0,0,0,0,0,0,[],[⟨1,2,122,861079398⟩]⟩
 else ⟨0,-7744300702,-6629985027,0,0,0,824176823,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨20588227365,-9475874138,0,0,0,28883451,0,0,0,[],[⟨2,1,286,576265243⟩]⟩
 else ⟨0,-5850177842,-6326354699,0,0,0,824176823,0,0,[],[]⟩)
 else (if j < 652 then ⟨17785205420,-5234001866,0,0,0,151815164,0,0,0,[],[⟨2,1,286,360259240⟩]⟩
 else (if j < 653 then ⟨0,-3522023019,-6022724370,0,0,0,824176823,0,0,[],[]⟩
 else ⟨19449813188,-5045525864,0,0,0,110798196,0,0,0,[],[⟨2,1,286,540471934⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1914789605,-5719094041,0,0,0,824176823,0,0,[],[]⟩
 else ⟨19047217595,-2229162440,0,0,0,59101380,0,0,0,[],[⟨2,1,286,500609589⟩]⟩)
 else (if j < 661 then ⟨0,-307556191,-5415463713,0,0,0,824176823,0,0,[],[]⟩
 else (if j < 701 then ⟨0,117956761,0,0,0,12463126,0,0,0,[],[⟨1,2,122,76823793⟩,⟨2,1,286,428887256⟩]⟩
 else ⟨20673452701,-12674591431,0,0,0,0,0,0,0,[],[⟨1,1,162,1267459143⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨21567194129,-9549562045,0,0,70881617,0,0,0,0,[],[⟨1,1,162,1122813638⟩]⟩
 else ⟨21408689240,-7162171533,0,0,41998166,28883451,0,0,0,[],[⟨1,1,162,1122813638⟩]⟩)
 else (if j < 717 then ⟨18909071739,-5717571157,0,0,1303749614,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨14997601219,-3810032063,0,0,1288154845,5196406,0,0,0,[],[]⟩
 else ⟨0,-1958740091,0,0,972846853,0,0,0,0,[],[⟨1,1,162,193185495⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨20088165678,-12199874977,0,0,0,0,0,0,0,[],[⟨1,2,186,1219987498⟩]⟩
 else (if j < 769 then ⟨20391796007,-9759899982,0,0,0,0,0,0,0,[],[⟨1,2,186,1219987498⟩]⟩
 else ⟨19775036731,-9676737223,0,0,0,0,0,0,0,[],[⟨1,2,186,1455668721⟩]⟩))
 else (if j < 777 then ⟨18009277785,-9823498821,0,0,0,0,0,0,0,[],[⟨1,2,186,1714342381⟩]⟩
 else (if j < 781 then ⟨16104335649,-8248873229,0,71978663,0,0,0,0,0,[],[⟨1,2,186,1587210507⟩]⟩
 else ⟨0,-5509298554,0,71978663,0,0,0,0,0,[],[⟨1,2,186,1391526601⟩]⟩))))))))

def b1742 : Book := ⟨34,true,false,-103419742509,-281205337310,7950783520,640166148,21228622111,1071603063925,151815164,0,⟨909,19,12,1,0,0,0,3⟩,b1742Rates⟩
def b1742Root : AcrossRates := ⟨8605467,70989139,2521187120,-1568848755,-580809378,2723451390,5,30⟩
def b1742Bid (p : Key) : Nat :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then 0
 else 0)
 else (if j < 56 then 0
 else (if j < 57 then 0
 else 0)))
 else (if j < 61 then (if j < 60 then 0
 else 0)
 else (if j < 62 then 0
 else (if j < 112 then 0
 else 0))))
 else (if j < 120 then (if j < 116 then (if j < 114 then 0
 else 0)
 else (if j < 117 then 0
 else (if j < 118 then 0
 else 0)))
 else (if j < 122 then (if j < 121 then 0
 else 0)
 else (if j < 168 then 0
 else (if j < 169 then 0
 else 0)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then 0
 else 0)
 else (if j < 174 then 0
 else (if j < 176 then 0
 else 0)))
 else (if j < 180 then (if j < 178 then 0
 else 0)
 else (if j < 181 then 0
 else (if j < 182 then 0
 else 0))))
 else (if j < 230 then (if j < 226 then (if j < 225 then 0
 else 0)
 else (if j < 228 then 0
 else (if j < 229 then 0
 else 0)))
 else (if j < 233 then (if j < 232 then 0
 else 0)
 else (if j < 234 then 0
 else (if j < 236 then 0
 else 0))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then 0
 else 0)
 else (if j < 241 then 0
 else (if j < 242 then 0
 else 0)))
 else (if j < 284 then (if j < 281 then 0
 else 0)
 else (if j < 285 then 0
 else (if j < 288 then 0
 else 0))))
 else (if j < 297 then (if j < 293 then (if j < 292 then 0
 else 0)
 else (if j < 294 then 0
 else (if j < 296 then 0
 else 0)))
 else (if j < 300 then (if j < 298 then 0
 else 0)
 else (if j < 301 then 0
 else (if j < 302 then 0
 else 0)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then 0
 else 0)
 else (if j < 341 then 0
 else (if j < 344 then 0
 else 0)))
 else (if j < 349 then (if j < 348 then 0
 else 0)
 else (if j < 352 then 0
 else (if j < 353 then 0
 else 0))))
 else (if j < 393 then (if j < 360 then (if j < 357 then 0
 else 0)
 else (if j < 361 then 0
 else (if j < 392 then 0
 else 0)))
 else (if j < 400 then (if j < 396 then 0
 else (if j < 397 then 0
 else 0))
 else (if j < 401 then 0
 else (if j < 404 then 0
 else 0)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then 0
 else 0)
 else (if j < 412 then 0
 else (if j < 413 then 0
 else 0)))
 else (if j < 420 then (if j < 417 then 0
 else 0)
 else (if j < 421 then 0
 else (if j < 452 then 0
 else 0))))
 else (if j < 464 then (if j < 457 then (if j < 456 then 0
 else 0)
 else (if j < 460 then 0
 else (if j < 461 then 0
 else 0)))
 else (if j < 468 then (if j < 465 then 0
 else 0)
 else (if j < 469 then 0
 else (if j < 472 then 0
 else 0)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then 0
 else 0)
 else (if j < 480 then 0
 else (if j < 481 then 0
 else 0)))
 else (if j < 516 then (if j < 513 then 0
 else 0)
 else (if j < 517 then 0
 else (if j < 520 then 0
 else 0))))
 else (if j < 532 then (if j < 525 then (if j < 524 then 0
 else 0)
 else (if j < 528 then 0
 else (if j < 529 then 0
 else 0)))
 else (if j < 536 then (if j < 533 then 0
 else 0)
 else (if j < 537 then 0
 else (if j < 540 then 0
 else 0))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then 0
 else 0)
 else (if j < 577 then 0
 else (if j < 580 then 0
 else 0)))
 else (if j < 585 then (if j < 584 then 0
 else 0)
 else (if j < 588 then 0
 else (if j < 589 then 0
 else 0))))
 else (if j < 601 then (if j < 596 then (if j < 593 then 0
 else 0)
 else (if j < 597 then 0
 else (if j < 600 then 0
 else 0)))
 else (if j < 640 then (if j < 637 then 0
 else 0)
 else (if j < 641 then 0
 else (if j < 644 then 0
 else 0)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then 0
 else 0)
 else (if j < 652 then 0
 else (if j < 653 then 0
 else 0)))
 else (if j < 660 then (if j < 657 then 0
 else 0)
 else (if j < 661 then 0
 else (if j < 701 then 0
 else 0))))
 else (if j < 761 then (if j < 713 then (if j < 709 then 0
 else 0)
 else (if j < 717 then 0
 else (if j < 721 then 0
 else 0)))
 else (if j < 773 then (if j < 765 then 0
 else (if j < 769 then 0
 else 0))
 else (if j < 777 then 0
 else (if j < 781 then 0
 else 0))))))))
def b1742Plan : CutPrice.Plan := ⟨true,1742,0,b1742Bid⟩

theorem b1742_upper : weightedUpper b1742 = 101244397454 := by decide +kernel

theorem b1742_private : PrivOK b1742 := by
  have a : groups.all (fun p => (b1742.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def b1742Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem b1742Test0 : b1742Keys0.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem b1742Test2 : b1742Keys2.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem b1742Test4 : b1742Keys4.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem b1742Test6 : b1742Keys6.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem b1742Test8 : b1742Keys8.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem b1742Test10 : b1742Keys10.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem b1742Test12 : b1742Keys12.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem b1742Test14 : b1742Keys14.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem b1742Test16 : b1742Keys16.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem b1742Test18 : b1742Keys18.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem b1742Test20 : b1742Keys20.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem b1742Test22 : b1742Keys22.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem b1742Test24 : b1742Keys24.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem b1742Test26 : b1742Keys26.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem b1742Test28 : b1742Keys28.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem b1742Test30 : b1742Keys30.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem b1742Test32 : b1742Keys32.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem b1742Test34 : b1742Keys34.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem b1742Test36 : b1742Keys36.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem b1742Test38 : b1742Keys38.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem b1742Test40 : b1742Keys40.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem b1742Test42 : b1742Keys42.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem b1742Test44 : b1742Keys44.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem b1742Test46 : b1742Keys46.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem b1742Test48 : b1742Keys48.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem b1742Test50 : b1742Keys50.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem b1742Test52 : b1742Keys52.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem b1742Test54 : b1742Keys54.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem b1742Test56 : b1742Keys56.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem b1742Test58 : b1742Keys58.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem b1742Test60 : b1742Keys60.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem b1742Test62 : b1742Keys62.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem b1742Test64 : b1742Keys64.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem b1742Test66 : b1742Keys66.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem b1742Test68 : b1742Keys68.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem b1742Test70 : b1742Keys70.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem b1742Test72 : b1742Keys72.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem b1742Test74 : b1742Keys74.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem b1742Test76 : b1742Keys76.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem b1742Test78 : b1742Keys78.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem b1742Test80 : b1742Keys80.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem b1742Test82 : b1742Keys82.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem b1742Test84 : b1742Keys84.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem b1742Test86 : b1742Keys86.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem b1742Test88 : b1742Keys88.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem b1742Test90 : b1742Keys90.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem b1742Test92 : b1742Keys92.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem b1742Test94 : b1742Keys94.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem b1742Test96 : b1742Keys96.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem b1742Test98 : b1742Keys98.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem b1742Test100 : b1742Keys100.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem b1742Test102 : b1742Keys102.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem b1742Test104 : b1742Keys104.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem b1742Test106 : b1742Keys106.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem b1742Test108 : b1742Keys108.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem b1742Test110 : b1742Keys110.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem b1742Test112 : b1742Keys112.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem b1742Test114 : b1742Keys114.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem b1742Test116 : b1742Keys116.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem b1742Test118 : b1742Keys118.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem b1742Test120 : b1742Keys120.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem b1742Test122 : b1742Keys122.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem b1742Test124 : b1742Keys124.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem b1742Test126 : b1742Keys126.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem b1742Test128 : b1742Keys128.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem b1742Test130 : b1742Keys130.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem b1742Test132 : b1742Keys132.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem b1742Test134 : b1742Keys134.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem b1742Test136 : b1742Keys136.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem b1742Test138 : b1742Keys138.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem b1742Test140 : b1742Keys140.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem b1742Test142 : b1742Keys142.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem b1742Test144 : b1742Keys144.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem b1742Test146 : b1742Keys146.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem b1742Test148 : b1742Keys148.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem b1742Test150 : b1742Keys150.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem b1742Test152 : b1742Keys152.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem b1742Test154 : b1742Keys154.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem b1742Test156 : b1742Keys156.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem b1742Test158 : b1742Keys158.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel
private def b1742Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem b1742Test160 : b1742Keys160.all (CutPrice.testP b1742 b1742Root b1742Plan) = true := by decide +kernel

theorem b1742_checked : CutPrice.Passed b1742 b1742Root b1742Plan := by
  apply CutPrice.read
  rw [show groups = b1742Keys0 ++ b1742Keys2 ++ b1742Keys4 ++ b1742Keys6 ++ b1742Keys8 ++ b1742Keys10 ++ b1742Keys12 ++ b1742Keys14 ++ b1742Keys16 ++ b1742Keys18 ++ b1742Keys20 ++ b1742Keys22 ++ b1742Keys24 ++ b1742Keys26 ++ b1742Keys28 ++ b1742Keys30 ++ b1742Keys32 ++ b1742Keys34 ++ b1742Keys36 ++ b1742Keys38 ++ b1742Keys40 ++ b1742Keys42 ++ b1742Keys44 ++ b1742Keys46 ++ b1742Keys48 ++ b1742Keys50 ++ b1742Keys52 ++ b1742Keys54 ++ b1742Keys56 ++ b1742Keys58 ++ b1742Keys60 ++ b1742Keys62 ++ b1742Keys64 ++ b1742Keys66 ++ b1742Keys68 ++ b1742Keys70 ++ b1742Keys72 ++ b1742Keys74 ++ b1742Keys76 ++ b1742Keys78 ++ b1742Keys80 ++ b1742Keys82 ++ b1742Keys84 ++ b1742Keys86 ++ b1742Keys88 ++ b1742Keys90 ++ b1742Keys92 ++ b1742Keys94 ++ b1742Keys96 ++ b1742Keys98 ++ b1742Keys100 ++ b1742Keys102 ++ b1742Keys104 ++ b1742Keys106 ++ b1742Keys108 ++ b1742Keys110 ++ b1742Keys112 ++ b1742Keys114 ++ b1742Keys116 ++ b1742Keys118 ++ b1742Keys120 ++ b1742Keys122 ++ b1742Keys124 ++ b1742Keys126 ++ b1742Keys128 ++ b1742Keys130 ++ b1742Keys132 ++ b1742Keys134 ++ b1742Keys136 ++ b1742Keys138 ++ b1742Keys140 ++ b1742Keys142 ++ b1742Keys144 ++ b1742Keys146 ++ b1742Keys148 ++ b1742Keys150 ++ b1742Keys152 ++ b1742Keys154 ++ b1742Keys156 ++ b1742Keys158 ++ b1742Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, b1742Test0, b1742Test2, b1742Test4, b1742Test6, b1742Test8, b1742Test10, b1742Test12, b1742Test14, b1742Test16, b1742Test18, b1742Test20, b1742Test22, b1742Test24, b1742Test26, b1742Test28, b1742Test30, b1742Test32, b1742Test34, b1742Test36, b1742Test38, b1742Test40, b1742Test42, b1742Test44, b1742Test46, b1742Test48, b1742Test50, b1742Test52, b1742Test54, b1742Test56, b1742Test58, b1742Test60, b1742Test62, b1742Test64, b1742Test66, b1742Test68, b1742Test70, b1742Test72, b1742Test74, b1742Test76, b1742Test78, b1742Test80, b1742Test82, b1742Test84, b1742Test86, b1742Test88, b1742Test90, b1742Test92, b1742Test94, b1742Test96, b1742Test98, b1742Test100, b1742Test102, b1742Test104, b1742Test106, b1742Test108, b1742Test110, b1742Test112, b1742Test114, b1742Test116, b1742Test118, b1742Test120, b1742Test122, b1742Test124, b1742Test126, b1742Test128, b1742Test130, b1742Test132, b1742Test134, b1742Test136, b1742Test138, b1742Test140, b1742Test142, b1742Test144, b1742Test146, b1742Test148, b1742Test150, b1742Test152, b1742Test154, b1742Test156, b1742Test158, b1742Test160]

end Erdos151.Order67.Master
