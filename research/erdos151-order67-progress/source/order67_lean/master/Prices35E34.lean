import order67_lean.master.SevenCheck

/-! Integer prices for H = 35 at 34 ≤ E ≤ 40. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p35_e34Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,164297962,0,441069783,0,0,[(9,448991758)],[]⟩
 else ⟨0,0,0,0,2427211620,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,117447376,164297962,0,281745338,294786336,241496004,[(10,608316203)],[]⟩
 else (if j < 57 then ⟨0,0,-563490676,0,164297962,0,529376356,0,0,[(8,360685185)],[]⟩
 else ⟨-289132547098,0,0,0,164297962,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-939579006,0,-563490676,117447376,164297962,0,281745338,903102539,0,[(9,608316203)],[]⟩
 else ⟨0,-27253575607,0,0,164297962,0,402792332,0,0,[(8,487269209)],[]⟩)
 else (if j < 62 then ⟨0,-291617502292,0,0,164297962,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-28665504824,-234894752,113855893,164297962,0,281745338,0,237904521,[(9,656709227)],[]⟩
 else ⟨-563490676,0,-1126981351,0,164297962,0,601722018,0,0,[(6,288339522)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-130728591056,0,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨-1503069682,0,-1126981351,117447376,164297962,0,281745338,1511418742,0,[(8,608316203)],[]⟩)
 else (if j < 117 then ⟨0,-29009756961,-563490676,0,164297962,0,498245922,0,0,[(7,391815619)],[]⟩
 else (if j < 118 then ⟨0,-264435828311,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨-396823191,-30101020737,-798385427,49602899,164297962,0,281745338,0,173651527,[(8,699161568)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-27047355809,0,0,164297962,0,353578466,0,0,[(7,536483075)],[]⟩
 else ⟨0,-133725522107,0,0,164297962,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-28365379135,-469789503,115437572,164297962,0,281745338,0,239486200,[(8,744995764)],[]⟩
 else (if j < 169 then ⟨-1126981351,0,-1690472027,0,164297962,0,783301391,0,0,[(5,106760150)],[]⟩
 else ⟨-77927272375,0,0,0,164297962,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-2066560358,0,-1690472027,117447376,164297962,0,942483032,0,0,[(7,305496925)],[]⟩
 else ⟨-563490676,-32530396514,-1126981351,0,164297962,0,572608543,0,0,[(5,317452997)],[]⟩)
 else (if j < 174 then ⟨-563490676,-236127172979,0,0,164297962,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-1503069682,-35114238782,-1361876103,117447376,164297962,0,400513331,0,0,[(7,489548209)],[]⟩
 else ⟨0,-29009756961,-563490676,0,164297962,0,456738677,0,0,[(6,433322864)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-120381530619,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨-939579006,-31593599228,-1033280179,117447376,164297962,0,384557431,0,241496004,[(7,673599494)],[]⟩)
 else (if j < 181 then ⟨0,-26841136010,0,0,164297962,0,1038245532,0,0,[(7,516087054)],[]⟩
 else (if j < 182 then ⟨0,-81436179284,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨0,-28072959675,-704684255,117447376,164297962,0,281745338,0,241496004,[(7,857650778)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-1690472027,0,-2936794359,0,164297962,0,890061541,0,0,[],[]⟩
 else ⟨-51526613035,0,0,0,164297962,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-1690472027,0,-2253962702,0,164297962,0,1064337050,0,0,[(8,320763666)],[]⟩
 else (if j < 229 then ⟨-1126981351,-34877489550,-1690472027,0,164297962,0,704745250,0,0,[(2,185316291)],[]⟩
 else ⟨-1126981351,-206691536295,0,0,164297962,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-2066560358,-37461331818,-1925366778,117447376,164297962,0,992510316,0,0,[(6,368367510)],[]⟩
 else ⟨-563490676,-32530396514,-1126981351,0,164297962,0,534037336,0,0,[(4,356024205)],[]⟩)
 else (if j < 234 then ⟨-563490676,-106474048456,0,0,164297962,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-1503069682,-35114238782,-1596770854,117447376,164297962,0,589714537,0,0,[(6,583094008)],[]⟩
 else ⟨-81584084,-29234113191,-665470780,10198010,164297962,0,483933371,0,0,[(6,406128169)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-72704748627,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨-939579006,-31593599228,-1268174930,117447376,164297962,0,353494674,0,241496004,[(6,797820507)],[]⟩)
 else (if j < 241 then ⟨0,-26634916212,0,0,164297962,0,692898660,0,0,[(6,578306206)],[]⟩
 else (if j < 242 then ⟨0,-55547495800,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨0,-28059388087,-939579006,116768796,164297962,0,281745338,0,240817424,[(6,1014130357)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-2253962702,0,-4381813113,0,248074044,0,890061541,0,0,[],[]⟩
 else ⟨-35658439917,0,0,0,164297962,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-1690472027,-37882900490,-2719963140,0,259297809,0,890061541,0,0,[],[]⟩
 else (if j < 288 then ⟨-1690472027,-176128918261,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨-1126981351,-35514831217,-1690472027,0,270521573,0,679275255,0,0,[(3,210786286)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-39210705395,-34877489550,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨-563490676,-33235080769,-1126981351,0,281745338,0,281745338,0,0,[(2,94230454),(3,514085749)],[]⟩)
 else (if j < 294 then ⟨-47164382183,-32530396514,0,0,164297962,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-1503069682,-35114238782,-1831665606,117447376,164297962,0,512025738,210067391,241496004,[(10,378035802)],[]⟩
 else ⟨0,-29714441216,-563490676,0,281745338,0,281745338,0,0,[(4,257398621),(5,350917582)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-49122345559,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨-939579006,-31593599228,-1503069682,117447376,164297962,0,281745338,1224512406,241496004,[(10,608316203)],[]⟩)
 else (if j < 301 then ⟨0,-26428696414,0,0,281745338,0,281745338,0,0,[(5,618677456)],[]⟩
 else (if j < 302 then ⟨0,-40219076053,0,0,164297962,0,0,0,0,[],[]⟩
 else ⟨0,-28072959675,-1174473758,117447376,164297962,0,281745338,0,241496004,[(10,608316203)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨16786549028,0,-11222200397,524490827,187234545,164297962,890061541,0,0,[],[]⟩
 else ⟨-5577906888,0,0,40249334,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨16614569222,-25058433164,-10948105679,616424637,273636904,164297962,869925158,0,0,[(5,20136382)],[]⟩
 else (if j < 344 then ⟨23852739039,-158911416513,0,40249334,0,0,0,0,0,[],[]⟩
 else ⟨16161265574,-25201605057,-11655607909,743523928,146537613,164297962,890061541,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨21787462323,-75707896022,0,40249334,0,164297962,0,0,0,[],[]⟩
 else ⟨19043237600,-16871601546,-8194015546,453713759,436347782,164297962,1013650068,0,0,[(4,553158159)],[]⟩)
 else (if j < 352 then ⟨22350952999,-45212002139,0,40249334,0,164297962,0,0,0,[],[]⟩
 else (if j < 353 then ⟨21762503772,-9831856483,-5474749373,184241822,705819719,164297962,281745338,0,0,[(4,885688133)],[]⟩
 else ⟨22914443674,-29576157822,0,40249334,0,164297962,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨23310424519,-4816810893,-3743790885,61188063,737354607,164297962,493269929,0,0,[(4,928173654)],[]⟩
 else ⟨23310424519,-19913608346,0,40249334,0,164297962,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-3014032202,-3383733972,71386073,788081436,164297962,285592631,0,0,[(4,339066804),(7,265402105)],[]⟩
 else (if j < 392 then ⟨0,-13331110700,0,40249334,0,164297962,0,0,0,[],[]⟩
 else ⟨15927260034,0,-20257584930,890061541,0,0,3780867568,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨327666179,0,0,40249334,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨19415316421,-25523519902,-11930644488,524490827,215213526,0,890061541,0,0,[],[]⟩
 else ⟨23289248364,-144115797919,0,40249334,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨16895842484,-24119549758,-10596514102,581265479,226105093,164297962,1832991930,0,0,[(10,5340507)],[]⟩
 else (if j < 404 then ⟨23852739039,-65177271815,0,40249334,0,0,0,0,0,[],[]⟩
 else ⟨18479746924,-18732255818,-8757506221,453713759,436347782,164297962,504509116,0,0,[(3,385552425)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨21787462323,-41129726623,0,40249334,0,164297962,0,0,0,[],[]⟩
 else ⟨22020275000,-9844671472,-5216978146,81584084,808477457,164297962,890061541,0,0,[],[]⟩)
 else (if j < 412 then ⟨22350952999,-27230715294,0,40249334,0,164297962,0,0,0,[],[]⟩
 else (if j < 413 then ⟨22946531514,-6514136230,-4183697967,25626122,830924986,164297962,653210610,0,0,[(3,807499044)],[]⟩
 else ⟨22888038665,-18377420471,0,40249334,0,164297962,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨23163211514,-4681108146,-3855102043,53605103,819701222,164297962,417884924,0,0,[(3,740804215)],[]⟩
 else ⟨23216634589,-12261447077,0,40249334,0,164297962,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-2950584550,-3526506119,81584084,808477457,164297962,281745338,0,0,[(2,896864470),(7,32657031)],[]⟩
 else (if j < 452 then ⟨0,-7799010103,0,40249334,0,164297962,0,0,0,[],[]⟩
 else ⟨18544774048,-29517037524,-14208024208,562872289,327189252,0,4513655146,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-41201950811,-208102833599,0,8031212896,0,0,0,0,0,[],[]⟩
 else ⟨19792854746,-24651738991,-11732820644,477298536,412763005,0,2559973708,0,0,[],[]⟩)
 else (if j < 460 then ⟨23289248364,-58026308021,0,40249334,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨23731757004,-11558300670,-5533140905,0,809733019,27686044,1964428579,0,0,[(2,392743485)],[]⟩
 else ⟨23852739039,-34273874154,0,40249334,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨21456784324,-11705325744,-5780468821,81584084,808477457,164297962,1306979289,0,0,[(2,470425668)],[]⟩
 else ⟨21787462323,-24096629852,0,40249334,0,164297962,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨22400998861,-8320916431,-4747188642,21136616,842148751,164297962,814104477,0,0,[(2,596198105)],[]⟩
 else (if j < 472 then ⟨22324547990,-16690010533,0,40249334,0,164297962,0,0,0,[],[]⟩
 else ⟨22577595031,-6922769827,-4518802295,59136555,830924986,164297962,328748044,0,0,[(2,561313496)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨22653143914,-11089282538,0,40249334,0,164297962,0,0,0,[],[]⟩
 else ⟨22816400838,-4811238822,-4089996794,81584084,808477457,164297962,336856479,0,0,[(2,553205062)],[]⟩)
 else (if j < 480 then ⟨22981739838,-6994877992,0,40249334,0,164297962,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-2785156794,-3761400870,81584084,808477457,164297962,285940914,0,0,[(2,604120626)],[]⟩
 else ⟨0,-3841925601,0,40249334,0,164297962,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-16306970337,-8338919815,0,0,0,890061541,0,0,[],[]⟩
 else ⟨-17000081438,-135497225480,0,5005979225,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-13653957839,-6762756943,0,0,0,890061541,0,0,[],[]⟩
 else (if j < 520 then ⟨23611243036,-29619613807,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-11229704746,-5639275242,0,0,0,890061541,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨24174733711,-18959028469,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9000788793,-5310679318,0,0,0,890061541,0,0,[],[]⟩)
 else (if j < 528 then ⟨24738224387,-12344594937,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-6771872840,-4982083394,0,0,0,890061541,0,0,[],[]⟩
 else ⟨22243467607,-9202454949,0,0,0,164297962,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-4601541502,-4653487470,0,0,0,890061541,0,0,[],[]⟩
 else ⟨17957768395,-4237834032,0,0,0,164297962,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-2672418306,-4324891546,0,0,0,890061541,0,0,[],[]⟩
 else (if j < 540 then ⟨19650325894,-2333075236,0,0,0,164297962,0,0,0,[],[]⟩
 else ⟨0,-838911412,-3996295622,0,0,0,890061541,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-475472284,0,0,0,164297962,0,0,0,[],[]⟩
 else ⟨-36013123129,-192536350552,0,7382609436,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-13488575903,-6905529090,0,0,0,890061541,0,0,[],[]⟩
 else (if j < 580 then ⟨18016891626,-29333973302,0,699293926,0,0,0,0,0,[],[]⟩
 else ⟨0,-10901108822,-5874169994,0,0,0,890061541,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨24174733711,-10339417596,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8672192869,-5545574070,0,0,0,890061541,0,0,[],[]⟩)
 else (if j < 588 then ⟨22662664494,-7686405097,0,0,280659554,115522732,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-6443276916,-5216978146,0,0,0,890061541,0,0,[],[]⟩
 else ⟨23035505007,-5714307506,0,0,677220624,113310503,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-4272945578,-4888382222,0,0,0,890061541,0,0,[],[]⟩
 else ⟨22344351746,-4380606179,0,0,930327136,164297962,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-2343822382,-4559786298,0,0,0,890061541,0,0,[],[]⟩
 else (if j < 600 then ⟨23287002195,-2066622626,0,0,899716077,133595236,0,0,0,[],[]⟩
 else ⟨0,-510315488,-4231190374,0,0,0,890061541,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-571088587,0,0,800263636,164297962,0,0,0,[],[]⟩
 else ⟨23324281487,-26861161914,0,610768472,0,0,0,0,0,[],[⟨1,2,122,766531037⟩]⟩)
 else (if j < 641 then ⟨0,-10670181468,-6109064745,0,0,0,890061541,0,0,[],[]⟩
 else (if j < 644 then ⟨28762696171,-10146734342,0,0,0,0,0,0,0,[],[⟨1,2,122,764660410⟩]⟩
 else ⟨0,-8343596945,-5780468821,0,0,0,890061541,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨25955805328,-7217416799,0,0,0,0,0,0,0,[],[⟨2,1,286,405860314⟩]⟩
 else ⟨0,-6114680992,-5451872897,0,0,0,890061541,0,0,[],[]⟩)
 else (if j < 652 then ⟨22895990161,-5446304134,0,0,0,164297962,0,0,0,[],[⟨2,1,286,371709697⟩]⟩
 else (if j < 653 then ⟨0,-3944349654,-5123276973,0,0,0,890061541,0,0,[],[]⟩
 else ⟨23491839323,-4328172679,0,0,0,164297962,0,0,0,[],[⟨2,1,286,460794110⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-2015226457,-4794681049,0,0,0,890061541,0,0,[],[]⟩
 else ⟨20115515320,-1636318970,0,0,0,164297962,0,0,0,[],[⟨2,1,286,398648037⟩]⟩)
 else (if j < 661 then ⟨0,-181719564,-4466085125,0,0,0,890061541,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1229258716,0,0,0,164297962,0,0,0,[],[⟨2,1,286,475080007⟩]⟩
 else ⟨25977080462,-12289296950,0,0,0,0,0,0,0,[],[⟨1,2,156,77283611⟩,⟨1,1,162,1151646084⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨26850422671,-9388372143,0,0,0,0,0,0,0,[],[⟨1,1,162,1173546518⟩]⟩
 else ⟨27179018595,-7041279107,0,0,0,0,0,0,0,[],[⟨1,1,162,1173546518⟩]⟩)
 else (if j < 717 then ⟨23735216515,-4380606179,0,0,0,164297962,0,0,0,[],[⟨1,1,162,930327136⟩]⟩
 else (if j < 721 then ⟨19317649811,-2684107507,0,0,1040928338,95297122,0,0,0,[],[]⟩
 else ⟨0,-2925644898,0,0,1243815281,82690968,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨25113385477,-11735465178,0,0,0,0,0,0,0,[],[⟨1,2,186,1173546518⟩]⟩
 else (if j < 769 then ⟨25406609554,-9565231382,0,0,0,0,0,0,0,[],[⟨1,2,186,1191232442⟩]⟩
 else ⟨25208324063,-9852545420,0,0,0,0,0,0,0,[],[⟨1,2,186,1454673149⟩]⟩))
 else (if j < 777 then ⟨24563236168,-8960056775,0,0,0,0,0,0,0,[],[⟨1,2,186,1600133588⟩]⟩
 else (if j < 781 then ⟨14290868689,-5525007713,0,0,0,0,0,0,0,[],[⟨1,2,186,1491337986⟩]⟩
 else ⟨0,-4265911007,0,0,0,0,0,0,0,[],[⟨1,2,186,1401402507⟩]⟩))))))))

def p35_e34 : Book := ⟨35,true,false,-62138490275,-339809626765,15765522536,3248940988,22616302739,1436795954488,164297962,40249334,⟨189,11,10,1,0,0,0,0⟩,p35_e34Rates⟩
def p35_e34Root : AcrossRates := ⟨18284852,90917191,1315787490,1884061616,-616614280,3384756273,4,40⟩

theorem p35_e34_upper : weightedUpper p35_e34 = -11240706133 := by decide +kernel

theorem p35_e34_private : PrivOK p35_e34 := by
  have a : groups.all (fun p => (p35_e34.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_e34Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_e34Test0 : p35_e34Keys0.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_e34Test2 : p35_e34Keys2.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_e34Test4 : p35_e34Keys4.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_e34Test6 : p35_e34Keys6.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_e34Test8 : p35_e34Keys8.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_e34Test10 : p35_e34Keys10.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_e34Test12 : p35_e34Keys12.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_e34Test14 : p35_e34Keys14.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_e34Test16 : p35_e34Keys16.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_e34Test18 : p35_e34Keys18.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_e34Test20 : p35_e34Keys20.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_e34Test22 : p35_e34Keys22.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_e34Test24 : p35_e34Keys24.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_e34Test26 : p35_e34Keys26.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_e34Test28 : p35_e34Keys28.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_e34Test30 : p35_e34Keys30.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_e34Test32 : p35_e34Keys32.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_e34Test34 : p35_e34Keys34.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_e34Test36 : p35_e34Keys36.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_e34Test38 : p35_e34Keys38.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_e34Test40 : p35_e34Keys40.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_e34Test42 : p35_e34Keys42.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_e34Test44 : p35_e34Keys44.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_e34Test46 : p35_e34Keys46.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_e34Test48 : p35_e34Keys48.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_e34Test50 : p35_e34Keys50.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_e34Test52 : p35_e34Keys52.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_e34Test54 : p35_e34Keys54.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_e34Test56 : p35_e34Keys56.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_e34Test58 : p35_e34Keys58.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_e34Test60 : p35_e34Keys60.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_e34Test62 : p35_e34Keys62.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_e34Test64 : p35_e34Keys64.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_e34Test66 : p35_e34Keys66.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_e34Test68 : p35_e34Keys68.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_e34Test70 : p35_e34Keys70.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_e34Test72 : p35_e34Keys72.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_e34Test74 : p35_e34Keys74.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_e34Test76 : p35_e34Keys76.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_e34Test78 : p35_e34Keys78.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_e34Test80 : p35_e34Keys80.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_e34Test82 : p35_e34Keys82.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_e34Test84 : p35_e34Keys84.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_e34Test86 : p35_e34Keys86.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_e34Test88 : p35_e34Keys88.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_e34Test90 : p35_e34Keys90.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_e34Test92 : p35_e34Keys92.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_e34Test94 : p35_e34Keys94.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_e34Test96 : p35_e34Keys96.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_e34Test98 : p35_e34Keys98.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_e34Test100 : p35_e34Keys100.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_e34Test102 : p35_e34Keys102.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_e34Test104 : p35_e34Keys104.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_e34Test106 : p35_e34Keys106.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_e34Test108 : p35_e34Keys108.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_e34Test110 : p35_e34Keys110.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_e34Test112 : p35_e34Keys112.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_e34Test114 : p35_e34Keys114.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_e34Test116 : p35_e34Keys116.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_e34Test118 : p35_e34Keys118.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_e34Test120 : p35_e34Keys120.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_e34Test122 : p35_e34Keys122.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_e34Test124 : p35_e34Keys124.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_e34Test126 : p35_e34Keys126.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_e34Test128 : p35_e34Keys128.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_e34Test130 : p35_e34Keys130.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_e34Test132 : p35_e34Keys132.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_e34Test134 : p35_e34Keys134.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_e34Test136 : p35_e34Keys136.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_e34Test138 : p35_e34Keys138.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_e34Test140 : p35_e34Keys140.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_e34Test142 : p35_e34Keys142.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_e34Test144 : p35_e34Keys144.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_e34Test146 : p35_e34Keys146.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_e34Test148 : p35_e34Keys148.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_e34Test150 : p35_e34Keys150.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_e34Test152 : p35_e34Keys152.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_e34Test154 : p35_e34Keys154.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_e34Test156 : p35_e34Keys156.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_e34Test158 : p35_e34Keys158.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel
private def p35_e34Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_e34Test160 : p35_e34Keys160.all (sevenTest false p35_e34 p35_e34Root) = true := by decide +kernel

theorem p35_e34_checked : SevenChecked false p35_e34 p35_e34Root := by
  apply seven_of_test
  rw [show groups = p35_e34Keys0 ++ p35_e34Keys2 ++ p35_e34Keys4 ++ p35_e34Keys6 ++ p35_e34Keys8 ++ p35_e34Keys10 ++ p35_e34Keys12 ++ p35_e34Keys14 ++ p35_e34Keys16 ++ p35_e34Keys18 ++ p35_e34Keys20 ++ p35_e34Keys22 ++ p35_e34Keys24 ++ p35_e34Keys26 ++ p35_e34Keys28 ++ p35_e34Keys30 ++ p35_e34Keys32 ++ p35_e34Keys34 ++ p35_e34Keys36 ++ p35_e34Keys38 ++ p35_e34Keys40 ++ p35_e34Keys42 ++ p35_e34Keys44 ++ p35_e34Keys46 ++ p35_e34Keys48 ++ p35_e34Keys50 ++ p35_e34Keys52 ++ p35_e34Keys54 ++ p35_e34Keys56 ++ p35_e34Keys58 ++ p35_e34Keys60 ++ p35_e34Keys62 ++ p35_e34Keys64 ++ p35_e34Keys66 ++ p35_e34Keys68 ++ p35_e34Keys70 ++ p35_e34Keys72 ++ p35_e34Keys74 ++ p35_e34Keys76 ++ p35_e34Keys78 ++ p35_e34Keys80 ++ p35_e34Keys82 ++ p35_e34Keys84 ++ p35_e34Keys86 ++ p35_e34Keys88 ++ p35_e34Keys90 ++ p35_e34Keys92 ++ p35_e34Keys94 ++ p35_e34Keys96 ++ p35_e34Keys98 ++ p35_e34Keys100 ++ p35_e34Keys102 ++ p35_e34Keys104 ++ p35_e34Keys106 ++ p35_e34Keys108 ++ p35_e34Keys110 ++ p35_e34Keys112 ++ p35_e34Keys114 ++ p35_e34Keys116 ++ p35_e34Keys118 ++ p35_e34Keys120 ++ p35_e34Keys122 ++ p35_e34Keys124 ++ p35_e34Keys126 ++ p35_e34Keys128 ++ p35_e34Keys130 ++ p35_e34Keys132 ++ p35_e34Keys134 ++ p35_e34Keys136 ++ p35_e34Keys138 ++ p35_e34Keys140 ++ p35_e34Keys142 ++ p35_e34Keys144 ++ p35_e34Keys146 ++ p35_e34Keys148 ++ p35_e34Keys150 ++ p35_e34Keys152 ++ p35_e34Keys154 ++ p35_e34Keys156 ++ p35_e34Keys158 ++ p35_e34Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_e34Test0, p35_e34Test2, p35_e34Test4, p35_e34Test6, p35_e34Test8, p35_e34Test10, p35_e34Test12, p35_e34Test14, p35_e34Test16, p35_e34Test18, p35_e34Test20, p35_e34Test22, p35_e34Test24, p35_e34Test26, p35_e34Test28, p35_e34Test30, p35_e34Test32, p35_e34Test34, p35_e34Test36, p35_e34Test38, p35_e34Test40, p35_e34Test42, p35_e34Test44, p35_e34Test46, p35_e34Test48, p35_e34Test50, p35_e34Test52, p35_e34Test54, p35_e34Test56, p35_e34Test58, p35_e34Test60, p35_e34Test62, p35_e34Test64, p35_e34Test66, p35_e34Test68, p35_e34Test70, p35_e34Test72, p35_e34Test74, p35_e34Test76, p35_e34Test78, p35_e34Test80, p35_e34Test82, p35_e34Test84, p35_e34Test86, p35_e34Test88, p35_e34Test90, p35_e34Test92, p35_e34Test94, p35_e34Test96, p35_e34Test98, p35_e34Test100, p35_e34Test102, p35_e34Test104, p35_e34Test106, p35_e34Test108, p35_e34Test110, p35_e34Test112, p35_e34Test114, p35_e34Test116, p35_e34Test118, p35_e34Test120, p35_e34Test122, p35_e34Test124, p35_e34Test126, p35_e34Test128, p35_e34Test130, p35_e34Test132, p35_e34Test134, p35_e34Test136, p35_e34Test138, p35_e34Test140, p35_e34Test142, p35_e34Test144, p35_e34Test146, p35_e34Test148, p35_e34Test150, p35_e34Test152, p35_e34Test154, p35_e34Test156, p35_e34Test158, p35_e34Test160]

end Erdos151.Order67.Master
