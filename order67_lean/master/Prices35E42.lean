import order67_lean.master.SevenCheck

/-! Integer prices for H = 35 at 42 ≤ E ≤ 42. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p35_e42Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,350216256,0,1158078255,0,0,[(9,25276836)],[]⟩
 else ⟨0,0,0,0,3776204367,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,546509123,350216256,0,896725379,1485603980,768621753,[(10,286629713)],[]⟩
 else (if j < 57 then ⟨0,0,-2139218656,0,350216256,0,1183355091,0,0,[],[]⟩
 else ⟨-440255470240,0,0,0,350216256,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-4372072983,0,-1793450757,546509123,350216256,0,896725379,1772233693,0,[(9,286629713)],[]⟩
 else ⟨0,-53048014699,0,0,350216256,0,1170783939,0,0,[(10,12571152)],[]⟩)
 else (if j < 62 then ⟨0,-442912498994,0,0,350216256,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-59659855906,-1093018246,525723552,350216256,0,896725379,0,747836182,[(9,286629713)],[]⟩
 else ⟨-1793450757,0,-3564911553,0,585470577,0,1183355091,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-200436302476,0,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨-6165523740,0,-3586901514,546509123,350216256,0,896725379,1485603980,0,[(6,286629713)],[]⟩)
 else (if j < 117 then ⟨0,-55367005393,-2240998663,0,350216256,0,1183355091,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-404785797436,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨-4372072983,-64949611900,-2886469003,546509123,350216256,0,896725379,577627711,0,[(8,286629713)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-52439709258,0,0,350216256,0,1181179499,0,0,[(11,2175592)],[]⟩
 else ⟨0,-204349494960,0,0,350216256,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-58859628127,-2186036492,534993239,350216256,0,896725379,0,757105869,[(2,3564515),(8,418842379)],[]⟩
 else (if j < 169 then ⟨-3586901514,0,-5347367329,0,731534179,0,1183355091,0,0,[],[]⟩
 else ⟨-120496579887,0,0,0,350216256,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-7958974497,0,-5380352272,546509123,350216256,0,896725379,2345493119,0,[(7,286629713)],[]⟩
 else ⟨-1793450757,-59281633045,-3564911553,0,610915579,0,1183355091,0,0,[],[]⟩)
 else (if j < 174 then ⟨-1793450757,-363072194363,0,0,350216256,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-6165523740,-69774129360,-4679919760,546509123,350216256,0,1504246161,0,0,[(7,163164367)],[]⟩
 else ⟨0,-54758699953,-1782455776,0,490296979,0,1183355091,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-185914226046,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨-3579676285,-62572421807,-3979487249,447459536,350216256,0,896725379,0,669572166,[(7,572868640)],[]⟩)
 else (if j < 181 then ⟨0,-51847151525,0,0,369678379,0,1183355091,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-125665936103,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨0,-58389513292,-3279054737,546509123,350216256,0,896725379,0,768621753,[(7,586374565)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-5844635035,0,-8108513720,58035345,838690033,0,1183355091,0,0,[],[]⟩
 else ⟨-80526718593,0,0,0,350216256,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-9752425255,0,-7173803029,546509123,350216256,0,2749956069,912344554,0,[],[]⟩
 else (if j < 229 then ⟨-3586901514,-65021541987,-5347367329,0,860406444,0,1124253798,0,0,[(7,59101294)],[]⟩
 else ⟨-3586901514,-317771689776,0,0,350216256,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-5011842777,-65757251660,-6473370517,178117658,350216256,0,896725379,0,0,[(6,954395275)],[]⟩
 else ⟨-1793450757,-59434303055,-3564911553,0,636360581,0,1183355091,0,0,[],[]⟩)
 else (if j < 234 then ⟨-1793450757,-165685506376,0,0,350216256,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-6165523740,-69774129360,-5772938006,546509123,350216256,0,1471354533,0,0,[(6,341687806)],[]⟩
 else ⟨0,-54150394512,-1782455776,0,639841451,0,1084075516,0,0,[(5,99279576)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-113794478071,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨-3881598321,-63478187913,-5072505494,485199790,350216256,0,896725379,0,707312420,[(6,731615531)],[]⟩)
 else (if j < 241 then ⟨0,-51276276077,0,0,498564224,0,1079914248,0,0,[(4,103440843)],[]⟩
 else (if j < 242 then ⟨0,-86952238539,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨0,-58375989807,-4372072983,545832949,350216256,0,896725379,0,767945579,[(6,837010777)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-7455655356,0,-10108995252,35231541,861493838,0,1183355091,0,0,[],[]⟩
 else ⟨-56544801817,0,0,0,350216256,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-5380352272,-68919063932,-7249043496,0,873237685,0,1183355091,0,0,[],[]⟩
 else (if j < 288 then ⟨-5380352272,-268884283675,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨-3586901514,-65180153690,-5347367329,0,880232907,0,1105108112,0,0,[(5,78246980)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-3586901514,-143663335948,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨-1793450757,-61517221438,-3586901514,0,896725379,0,950767036,0,0,[(4,232588055)],[]⟩)
 else (if j < 294 then ⟨-1793450757,-100727386200,0,0,350216256,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-6031557531,-69472705390,-6865956252,529763347,366962032,0,1302980453,0,0,[],[]⟩
 else ⟨0,-56205465933,-1793450757,0,896725379,0,896725379,0,0,[(5,286629713)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-78362685948,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨-4372072983,-64949611900,-6165523740,546509123,350216256,0,896725379,0,768621753,[(10,286629713)],[]⟩)
 else (if j < 301 then ⟨0,-50705400629,0,0,891227888,0,896725379,0,0,[(4,28667895),(5,257961818)],[]⟩
 else (if j < 302 then ⟨0,-64226485494,0,0,350216256,0,0,0,0,[],[]⟩
 else ⟨0,-58389513292,-5465091229,546509123,350216256,0,896725379,0,768621753,[(10,286629713)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨31734007529,0,-14103871434,556956766,591706587,350216256,1183355091,0,0,[],[]⟩
 else ⟨-7272948524,0,0,128103626,0,350216256,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨32897902352,-33472010423,-13094616849,634276885,549078206,350216256,1177813913,0,0,[(9,5541179)],[]⟩
 else (if j < 344 then ⟨36947288428,-246375460963,0,128103626,0,350216256,0,0,0,[],[]⟩
 else ⟨34797667189,-29110300201,-11165524746,619613252,524640317,350216256,1111346919,0,0,[(7,72008173)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨38729744204,-115532317465,0,128103626,0,350216256,0,0,0,[],[]⟩
 else ⟨39085339779,-19688609715,-6251547954,306461151,876893941,350216256,1183355091,0,0,[],[]⟩)
 else (if j < 352 then ⟨40512199981,-68873368487,0,128103626,0,350216256,0,0,0,[],[]⟩
 else (if j < 353 then ⟨42207774868,-12556188611,-2794118035,138963737,882391431,350216256,1311611521,0,0,[],[]⟩
 else ⟨42294655757,-44652666110,0,128103626,0,350216256,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨44583712285,-8516175583,-576431005,64778532,1041199320,350216256,1296097158,0,0,[],[]⟩
 else ⟨44077111533,-29407262374,0,128103626,0,350216256,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5411927616,1173373496,50890004,1132465088,350216256,896725379,0,0,[(3,286629713)],[]⟩
 else (if j < 392 then ⟨0,-18649507957,0,128103626,0,350216256,0,0,0,[],[]⟩
 else ⟨34839516523,0,-19301069501,646393681,536961411,0,4037880698,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨7995323598,0,0,128103626,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨38193375414,-31944257305,-13862016171,449968292,710210945,0,2945515210,0,0,[],[]⟩
 else ⟨40768292743,-206454254672,0,128103626,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨32954244299,-32644808529,-13024189414,627234142,556120950,350216256,2024001960,0,0,[],[]⟩
 else (if j < 404 then ⟨42550748520,-96249865095,0,128103626,0,0,0,0,0,[],[]⟩
 else ⟨37258904079,-23028490777,-8088978634,311958641,871396450,350216256,1797170557,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨38729744204,-63662588487,0,128103626,0,350216256,0,0,0,[],[]⟩
 else ⟨41255176657,-14106044227,-4081711075,35231541,1148123551,350216256,1925202282,0,0,[],[]⟩)
 else (if j < 412 then ⟨40512199981,-41949849931,0,128103626,0,350216256,0,0,0,[],[]⟩
 else (if j < 413 then ⟨43242932277,-10330791055,-2031635513,9569061,1148123551,350216256,1517893455,0,0,[],[]⟩
 else ⟨42294655757,-28209224487,0,128103626,0,350216256,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨44642824562,-7730373116,-533746027,46063535,1113431812,350216256,1291849663,0,0,[(2,229552783),(3,302014491)],[]⟩
 else ⟨44077111533,-18454655599,0,128103626,0,350216256,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5377590863,840325616,92520989,1090834103,350216256,896725379,0,0,[(2,286629713)],[]⟩
 else (if j < 452 then ⟨0,-10977833314,0,128103626,0,350216256,0,0,0,[],[]⟩
 else ⟨35312735682,-37827349259,-18423726487,587241286,549762096,0,3005176028,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨38985836967,-172774191990,0,128103626,0,0,0,0,0,[],[]⟩
 else ⟨38146159182,-31400320963,-14025543938,455870321,727484771,0,1908234907,0,0,[],[]⟩)
 else (if j < 460 then ⟨40768292743,-81797939900,0,128103626,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨43575577524,-19253296447,-7457223344,0,1183355091,0,1469058191,0,0,[(9,39676977)],[]⟩
 else ⟨42550748520,-50314127346,0,128103626,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨39754573209,-16665827336,-5616797198,0,1171611244,350216256,1474057124,0,0,[(2,733225995)],[]⟩
 else ⟨38729744204,-37906019745,0,128103626,0,350216256,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨41537028985,-12677493202,-3776371053,0,1159867398,350216256,1714566347,0,0,[],[]⟩
 else (if j < 472 then ⟨40512199981,-26298204289,0,128103626,0,350216256,0,0,0,[],[]⟩
 else ⟨42895437340,-10129930363,-2281421423,34547651,1148123551,350216256,1310522949,0,0,[(2,338077213)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨42294655757,-17665651315,0,128103626,0,350216256,0,0,0,[],[]⟩
 else ⟨43544667110,-7144568627,-953125141,47348337,1135664810,350216256,1097004599,0,0,[(2,183579388)],[]⟩)
 else (if j < 480 then ⟨43221645955,-10868059600,0,128103626,0,350216256,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-4344248868,-252692630,60149022,1123206069,350216256,896725379,0,0,[(2,343013449)],[]⟩
 else ⟨0,-3872771132,0,0,128103626,350216256,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-25065354250,-12873068555,0,0,0,1183355091,0,0,[],[]⟩
 else ⟨-8716201104,-168814635425,0,6090858384,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-21620937629,-10608138379,0,0,0,1183355091,0,0,[],[]⟩
 else (if j < 520 then ⟨41793121747,-40545990436,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-18176521008,-8343208203,0,0,0,1183355091,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨43575577524,-27315167816,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-14732104387,-6078278027,0,0,0,1183355091,0,0,[],[]⟩)
 else (if j < 528 then ⟨39754573209,-22043713184,0,0,0,350216256,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-11287687765,-3859766018,0,0,0,1183355091,0,0,[],[]⟩
 else ⟨41194113653,-14701897559,0,0,0,350216256,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7953543818,-2746575898,0,0,0,1183355091,0,0,[],[]⟩
 else ⟨33158537389,-6236065396,0,0,0,350216256,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5132445932,-2046143387,0,0,0,1183355091,0,0,[],[]⟩
 else (if j < 540 then ⟨36123900076,-3270702709,0,0,0,350216256,0,0,0,[],[]⟩
 else ⟨0,-2496390024,-1345710875,0,0,0,1183355091,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-305340021,0,0,0,350216256,0,0,0,[],[]⟩
 else ⟨-6959160486,-163543513570,0,5871228307,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-20958960707,-10709918386,0,0,0,1183355091,0,0,[],[]⟩
 else (if j < 580 then ⟨37969102554,-30028527603,0,478002399,0,0,0,0,0,[],[]⟩
 else ⟨0,-17514544086,-8444988210,0,0,0,1183355091,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨36997588771,-15528613321,0,0,0,350216256,0,0,0,[],[]⟩
 else ⟨0,-14070127465,-6226476201,0,0,0,1183355091,0,0,[],[]⟩)
 else (if j < 588 then ⟨40985960317,-12084196700,0,0,102563783,273254561,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-10625710844,-4540026655,0,0,0,1183355091,0,0,[],[]⟩
 else ⟨41094913245,-8639780079,0,0,635774253,302828541,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7253111306,-3839594144,0,0,0,1183355091,0,0,[],[]⟩
 else ⟨41680211153,-5755011614,0,0,1069603404,308585271,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-4432013421,-3139161633,0,0,0,1183355091,0,0,[],[]⟩
 else (if j < 600 then ⟨42171104720,-2998634263,0,0,1180254914,319062218,0,0,0,[],[]⟩
 else ⟨0,-1795957513,-2438729121,0,0,0,1183355091,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-490381999,0,0,1060332687,350216256,0,0,0,[],[]⟩
 else ⟨48535049793,-21738304519,0,68802924,0,0,0,0,0,[],[⟨1,2,122,1215391906⟩]⟩)
 else (if j < 641 then ⟨0,-16852567165,-8593186384,0,0,0,1183355091,0,0,[],[]⟩
 else (if j < 644 then ⟨50192579781,-14206746303,0,0,0,0,0,0,0,[],[⟨1,2,122,1102833710⟩]⟩
 else ⟨0,-13408150543,-6411518178,0,0,0,1183355091,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨47326922953,-11670430635,0,0,0,0,0,0,0,[],[⟨2,1,286,656296551⟩]⟩
 else ⟨0,-9963733922,-5633044901,0,0,0,1183355091,0,0,[],[]⟩)
 else (if j < 652 then ⟨40514878810,-7944249985,0,0,0,350216256,0,0,0,[],[⟨2,1,286,486912704⟩]⟩
 else (if j < 653 then ⟨0,-6552678795,-4932612390,0,0,0,1183355091,0,0,[],[]⟩
 else ⟨41249237990,-4944960629,0,0,0,350216256,0,0,0,[],[⟨2,1,286,498221594⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-3731580910,-4232179878,0,0,0,1183355091,0,0,[],[]⟩
 else ⟨42844030773,-4399878639,0,0,0,338733383,0,0,0,[],[⟨2,1,286,719789200⟩]⟩)
 else (if j < 661 then ⟨0,-1095525001,-3531747367,0,0,0,1183355091,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1693469785,0,0,0,330988461,0,0,0,[],[⟨2,1,286,695609925⟩]⟩
 else ⟨46753674363,-18974360114,0,0,302890101,0,0,0,0,[],[⟨1,1,162,1594545910⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨48258673396,-14831071284,0,0,0,0,0,0,0,[],[⟨1,2,156,157462628⟩,⟨1,1,162,1681903916⟩]⟩
 else ⟨48760319588,-11384616069,0,0,0,0,0,0,0,[],[⟨1,1,162,1897436011⟩]⟩)
 else (if j < 717 then ⟨41902481197,-8689080204,0,0,0,350216256,0,0,0,[],[⟨1,1,162,1620463117⟩]⟩
 else (if j < 721 then ⟨39604566222,-5993544340,0,0,1925208451,118714284,0,0,0,[],[]⟩
 else ⟨0,-1693469785,0,0,1706431163,15777148,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨45236790882,-18974360114,0,0,0,0,0,0,0,[],[⟨1,2,186,1897436011⟩]⟩
 else (if j < 769 then ⟨45082914614,-19562775802,0,0,0,0,0,0,0,[],[⟨1,2,186,2324590401⟩]⟩
 else ⟨44466746233,-18434950315,0,0,0,0,0,0,0,[],[⟨1,2,186,2602469436⟩]⟩))
 else (if j < 777 then ⟨41200690641,-13990118781,0,0,0,0,0,0,0,[],[⟨1,2,186,2537473485⟩]⟩
 else (if j < 781 then ⟨47008875490,-11137588026,0,0,0,0,0,0,0,[],[⟨1,2,186,2412258730⟩]⟩
 else ⟨0,-5908915036,0,0,0,0,0,0,0,[],[⟨1,2,186,2038782088⟩]⟩))))))))

def p35_e42 : Book := ⟨35,true,false,66098019830,-528668611329,38359250819,8471281462,37430920241,2981132738285,350216256,128103626,⟨2007,19,10,1,0,0,0,0⟩,p35_e42Rates⟩
def p35_e42Root : AcrossRates := ⟨44862990,0,-179451962,9467247186,672944856,1211300740,4,42⟩

theorem p35_e42_upper : weightedUpper p35_e42 = -367712271 := by decide +kernel

theorem p35_e42_private : PrivOK p35_e42 := by
  have a : groups.all (fun p => (p35_e42.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_e42Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_e42Test0 : p35_e42Keys0.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_e42Test2 : p35_e42Keys2.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_e42Test4 : p35_e42Keys4.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_e42Test6 : p35_e42Keys6.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_e42Test8 : p35_e42Keys8.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_e42Test10 : p35_e42Keys10.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_e42Test12 : p35_e42Keys12.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_e42Test14 : p35_e42Keys14.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_e42Test16 : p35_e42Keys16.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_e42Test18 : p35_e42Keys18.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_e42Test20 : p35_e42Keys20.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_e42Test22 : p35_e42Keys22.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_e42Test24 : p35_e42Keys24.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_e42Test26 : p35_e42Keys26.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_e42Test28 : p35_e42Keys28.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_e42Test30 : p35_e42Keys30.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_e42Test32 : p35_e42Keys32.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_e42Test34 : p35_e42Keys34.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_e42Test36 : p35_e42Keys36.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_e42Test38 : p35_e42Keys38.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_e42Test40 : p35_e42Keys40.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_e42Test42 : p35_e42Keys42.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_e42Test44 : p35_e42Keys44.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_e42Test46 : p35_e42Keys46.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_e42Test48 : p35_e42Keys48.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_e42Test50 : p35_e42Keys50.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_e42Test52 : p35_e42Keys52.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_e42Test54 : p35_e42Keys54.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_e42Test56 : p35_e42Keys56.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_e42Test58 : p35_e42Keys58.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_e42Test60 : p35_e42Keys60.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_e42Test62 : p35_e42Keys62.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_e42Test64 : p35_e42Keys64.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_e42Test66 : p35_e42Keys66.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_e42Test68 : p35_e42Keys68.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_e42Test70 : p35_e42Keys70.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_e42Test72 : p35_e42Keys72.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_e42Test74 : p35_e42Keys74.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_e42Test76 : p35_e42Keys76.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_e42Test78 : p35_e42Keys78.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_e42Test80 : p35_e42Keys80.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_e42Test82 : p35_e42Keys82.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_e42Test84 : p35_e42Keys84.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_e42Test86 : p35_e42Keys86.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_e42Test88 : p35_e42Keys88.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_e42Test90 : p35_e42Keys90.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_e42Test92 : p35_e42Keys92.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_e42Test94 : p35_e42Keys94.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_e42Test96 : p35_e42Keys96.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_e42Test98 : p35_e42Keys98.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_e42Test100 : p35_e42Keys100.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_e42Test102 : p35_e42Keys102.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_e42Test104 : p35_e42Keys104.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_e42Test106 : p35_e42Keys106.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_e42Test108 : p35_e42Keys108.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_e42Test110 : p35_e42Keys110.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_e42Test112 : p35_e42Keys112.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_e42Test114 : p35_e42Keys114.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_e42Test116 : p35_e42Keys116.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_e42Test118 : p35_e42Keys118.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_e42Test120 : p35_e42Keys120.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_e42Test122 : p35_e42Keys122.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_e42Test124 : p35_e42Keys124.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_e42Test126 : p35_e42Keys126.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_e42Test128 : p35_e42Keys128.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_e42Test130 : p35_e42Keys130.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_e42Test132 : p35_e42Keys132.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_e42Test134 : p35_e42Keys134.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_e42Test136 : p35_e42Keys136.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_e42Test138 : p35_e42Keys138.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_e42Test140 : p35_e42Keys140.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_e42Test142 : p35_e42Keys142.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_e42Test144 : p35_e42Keys144.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_e42Test146 : p35_e42Keys146.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_e42Test148 : p35_e42Keys148.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_e42Test150 : p35_e42Keys150.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_e42Test152 : p35_e42Keys152.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_e42Test154 : p35_e42Keys154.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_e42Test156 : p35_e42Keys156.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_e42Test158 : p35_e42Keys158.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel
private def p35_e42Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_e42Test160 : p35_e42Keys160.all (sevenTest false p35_e42 p35_e42Root) = true := by decide +kernel

theorem p35_e42_checked : SevenChecked false p35_e42 p35_e42Root := by
  apply seven_of_test
  rw [show groups = p35_e42Keys0 ++ p35_e42Keys2 ++ p35_e42Keys4 ++ p35_e42Keys6 ++ p35_e42Keys8 ++ p35_e42Keys10 ++ p35_e42Keys12 ++ p35_e42Keys14 ++ p35_e42Keys16 ++ p35_e42Keys18 ++ p35_e42Keys20 ++ p35_e42Keys22 ++ p35_e42Keys24 ++ p35_e42Keys26 ++ p35_e42Keys28 ++ p35_e42Keys30 ++ p35_e42Keys32 ++ p35_e42Keys34 ++ p35_e42Keys36 ++ p35_e42Keys38 ++ p35_e42Keys40 ++ p35_e42Keys42 ++ p35_e42Keys44 ++ p35_e42Keys46 ++ p35_e42Keys48 ++ p35_e42Keys50 ++ p35_e42Keys52 ++ p35_e42Keys54 ++ p35_e42Keys56 ++ p35_e42Keys58 ++ p35_e42Keys60 ++ p35_e42Keys62 ++ p35_e42Keys64 ++ p35_e42Keys66 ++ p35_e42Keys68 ++ p35_e42Keys70 ++ p35_e42Keys72 ++ p35_e42Keys74 ++ p35_e42Keys76 ++ p35_e42Keys78 ++ p35_e42Keys80 ++ p35_e42Keys82 ++ p35_e42Keys84 ++ p35_e42Keys86 ++ p35_e42Keys88 ++ p35_e42Keys90 ++ p35_e42Keys92 ++ p35_e42Keys94 ++ p35_e42Keys96 ++ p35_e42Keys98 ++ p35_e42Keys100 ++ p35_e42Keys102 ++ p35_e42Keys104 ++ p35_e42Keys106 ++ p35_e42Keys108 ++ p35_e42Keys110 ++ p35_e42Keys112 ++ p35_e42Keys114 ++ p35_e42Keys116 ++ p35_e42Keys118 ++ p35_e42Keys120 ++ p35_e42Keys122 ++ p35_e42Keys124 ++ p35_e42Keys126 ++ p35_e42Keys128 ++ p35_e42Keys130 ++ p35_e42Keys132 ++ p35_e42Keys134 ++ p35_e42Keys136 ++ p35_e42Keys138 ++ p35_e42Keys140 ++ p35_e42Keys142 ++ p35_e42Keys144 ++ p35_e42Keys146 ++ p35_e42Keys148 ++ p35_e42Keys150 ++ p35_e42Keys152 ++ p35_e42Keys154 ++ p35_e42Keys156 ++ p35_e42Keys158 ++ p35_e42Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_e42Test0, p35_e42Test2, p35_e42Test4, p35_e42Test6, p35_e42Test8, p35_e42Test10, p35_e42Test12, p35_e42Test14, p35_e42Test16, p35_e42Test18, p35_e42Test20, p35_e42Test22, p35_e42Test24, p35_e42Test26, p35_e42Test28, p35_e42Test30, p35_e42Test32, p35_e42Test34, p35_e42Test36, p35_e42Test38, p35_e42Test40, p35_e42Test42, p35_e42Test44, p35_e42Test46, p35_e42Test48, p35_e42Test50, p35_e42Test52, p35_e42Test54, p35_e42Test56, p35_e42Test58, p35_e42Test60, p35_e42Test62, p35_e42Test64, p35_e42Test66, p35_e42Test68, p35_e42Test70, p35_e42Test72, p35_e42Test74, p35_e42Test76, p35_e42Test78, p35_e42Test80, p35_e42Test82, p35_e42Test84, p35_e42Test86, p35_e42Test88, p35_e42Test90, p35_e42Test92, p35_e42Test94, p35_e42Test96, p35_e42Test98, p35_e42Test100, p35_e42Test102, p35_e42Test104, p35_e42Test106, p35_e42Test108, p35_e42Test110, p35_e42Test112, p35_e42Test114, p35_e42Test116, p35_e42Test118, p35_e42Test120, p35_e42Test122, p35_e42Test124, p35_e42Test126, p35_e42Test128, p35_e42Test130, p35_e42Test132, p35_e42Test134, p35_e42Test136, p35_e42Test138, p35_e42Test140, p35_e42Test142, p35_e42Test144, p35_e42Test146, p35_e42Test148, p35_e42Test150, p35_e42Test152, p35_e42Test154, p35_e42Test156, p35_e42Test158, p35_e42Test160]

end Erdos151.Order67.Master
