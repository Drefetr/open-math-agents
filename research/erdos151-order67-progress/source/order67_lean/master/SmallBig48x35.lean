import order67_lean.master.CleanCheck

/-! Integer prices for H = 35 at 48 ≤ E ≤ 52. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def small35_clean48Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-1173083468,20254942,39678589,0,1752183522,0,0,[],[]⟩
 else ⟨0,0,0,0,1101242335,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-59517883,379856129,39678589,0,419534718,1338886938,359601186,[(10,861756289)],[]⟩
 else (if j < 57 then ⟨0,0,-2012152903,114290543,39678589,0,1986118550,0,0,[],[]⟩
 else ⟨-131218924541,0,0,20254942,39678589,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-1062262345,0,-898587318,379856129,39678589,0,419534718,1710077728,0,[(9,817159426)],[]⟩
 else ⟨0,-141998935941,-1932795726,140175561,39678589,0,419534718,0,0,[(4,223711163),(9,593448263)],[]⟩)
 else (if j < 62 then ⟨0,-131377638895,0,20254942,39678589,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-19998564799,-782858101,378202854,39678589,0,419534718,892591292,357947912,[(9,917546669)],[]⟩
 else ⟨-307938263,0,-2851222338,114290543,39678589,0,2068592193,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-56909462271,0,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨-1554959613,0,-1737656753,379856129,39678589,0,419534718,2527237154,0,[(8,817159426)],[]⟩)
 else (if j < 117 then ⟨-306803514,-117489630719,-4267696033,153401757,39678589,0,419534718,0,0,[(9,817159426)],[]⟩
 else (if j < 118 then ⟨-228581085,-113749057810,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨-1356566670,-22952940757,-1539263810,364976658,39678589,0,419534718,703762512,344721716,[(8,817159426)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-62672513060,-2692507984,141828835,39678589,0,419534718,0,0,[(3,172991724),(9,644167702)],[]⟩
 else ⟨0,-57068176625,0,20254942,39678589,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-19886142131,-1506198320,376549580,39678589,0,419534718,446295646,356294637,[(8,882452710)],[]⟩
 else (if j < 169 then ⟨-752482088,0,-3690291773,143482110,39678589,0,2230215780,0,0,[],[]⟩
 else ⟨-32139641514,0,0,20254942,39678589,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-2047656881,0,-2576726188,379856129,39678589,0,419534718,3344396580,0,[(7,817159426)],[]⟩
 else ⟨-692964205,-106729848355,-3650613185,153401757,39678589,0,419534718,0,0,[(3,161971495),(9,655187931)],[]⟩)
 else (if j < 174 then ⟨-536519348,-95504600199,0,75179328,39678589,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-1968299704,-26074275135,-2477529717,379856129,39678589,0,419534718,13473456969,0,[(7,2508604049)],[]⟩
 else ⟨-613607028,-54028834989,-3571256008,153401757,39678589,0,419534718,0,0,[(9,817159426)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-457162171,-48139595539,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨-1783132957,-22992619346,-2298976068,366629933,39678589,0,419534718,4509985085,346374990,[(7,1365962335)],[]⟩)
 else (if j < 181 then ⟨0,-35342963764,-3452220242,101942986,39678589,0,419534718,0,0,[(9,817159426)],[]⟩
 else (if j < 182 then ⟨0,-32298355868,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨0,-19872915935,-2279136774,379856129,39678589,0,419534718,0,359601186,[(7,817159426)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-1454945960,0,-4549200503,150095208,39678589,0,2299828457,0,0,[],[]⟩
 else ⟨-19754731135,0,0,20254942,39678589,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-2445786846,0,-3296759857,367952552,39678589,0,1877918250,0,0,[(9,87668317)],[]⟩
 else (if j < 229 then ⟨-2245347905,-27569836891,-5655905629,347772258,39678589,0,2266789389,0,0,[],[]⟩
 else ⟨-1375588783,-75050872546,0,20254942,39678589,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-2368413598,-65396839729,-3217402680,368283207,39678589,0,419534718,2384373051,0,[(6,817159426)],[]⟩
 else ⟨-2289056421,-25819670858,-5699614145,368283207,39678589,0,1868285046,0,0,[],[]⟩)
 else (if j < 234 then ⟨-1296231606,-38371945019,0,20254942,39678589,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-2289056421,-25819670858,-3138045503,368283207,39678589,0,419534718,19541927965,0,[(6,817159426)],[]⟩
 else ⟨-1249939919,-30783428023,-4660497643,208323320,39678589,0,615577533,0,0,[(9,621116611)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-1216874429,-26092731058,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨-2209699244,-23032297935,-3058688326,368283207,39678589,0,419534718,5673746689,348028265,[(6,1639816832)],[]⟩)
 else (if j < 241 then ⟨0,-22415906979,-4211932500,116117050,39678589,0,419534718,0,0,[(9,817159426)],[]⟩
 else (if j < 242 then ⟨0,-19913445490,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨0,-19783639110,-3009090090,374896305,44638412,0,419534718,0,359601186,[(6,817159426)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-3204176484,0,-6637880051,358363560,39678589,0,2956471719,0,0,[],[]⟩
 else ⟨-12323784908,0,0,20254942,39678589,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-3154578248,-30457964760,-6588281816,363323384,39678589,0,2204196192,0,0,[],[]⟩
 else (if j < 288 then ⟨-2214658218,-52919006023,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨-3177724092,-28240653310,-6578362168,374896305,44638412,0,1607733377,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-2135301041,-27765225063,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨-3025622835,-25819670858,-6459326403,368283207,39678589,0,1081773213,0,0,[(9,154920931)],[]⟩)
 else (if j < 294 then ⟨-3802960253,-18163049032,0,20254942,39678589,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-3038849032,-25856042897,-3897757761,369936482,39678589,0,812479242,1731152856,349681539,[(10,424214902)],[]⟩
 else ⟨-1976586687,-19153582048,-5410290254,206670045,39678589,0,593840824,0,0,[(9,642853319)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-2043982817,-15052449785,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨-2959491854,-23071976523,-3818400584,369936482,39678589,0,474729260,4341091485,349681539,[(10,761964884)],[]⟩)
 else (if j < 301 then ⟨0,-15171887944,-4971644758,146788659,39678589,0,419534718,0,0,[(9,817159426)],[]⟩
 else (if j < 302 then ⟨0,-12482499263,0,20254942,39678589,0,0,0,0,[],[]⟩
 else ⟨0,-19694362286,-3739043407,369936482,49598236,0,419534718,4992233379,359601186,[(10,817159426)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨1989610805,0,-19214770862,1236694143,0,39678589,7843365249,0,0,[],[]⟩
 else ⟨-8871773857,0,0,59933531,0,39678589,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨2068967982,-37882426500,-19125494037,1236694143,0,39678589,6231215279,0,0,[(10,444387867)],[]⟩
 else (if j < 344 then ⟨11483052880,-110804621898,0,59933531,0,39678589,0,0,0,[],[]⟩
 else ⟨2148325160,-34744987768,-19036217213,1236694143,0,39678589,4873905438,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨11562410058,-49898856040,0,59933531,0,39678589,0,0,0,[],[]⟩
 else ⟨2227682337,-31607549035,-18946940389,1236694143,0,39678589,3771435726,0,0,[],[]⟩)
 else (if j < 352 then ⟨11641767235,-29544029303,0,59933531,0,39678589,0,0,0,[],[]⟩
 else (if j < 353 then ⟨2307039514,-28470110303,-18857663564,1236694143,0,39678589,2923806145,0,0,[(10,417604820)],[]⟩
 else ⟨11721124412,-19326937346,0,59933531,0,39678589,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5793909454,-17859482381,-15360873977,810755048,425939095,39678589,2965063067,0,0,[(10,323489318)],[]⟩
 else ⟨11800481589,-13164939301,0,59933531,0,39678589,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-15817234603,-15291436447,813234960,423459184,39678589,2542957546,0,0,[(3,271382179),(10,233642964)],[]⟩
 else (if j < 392 then ⟨0,-9030488211,0,59933531,0,39678589,0,0,0,[],[]⟩
 else ⟨1869743743,0,-20053840297,1236694143,0,39678589,11370188249,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨11283828641,0,0,59933531,0,39678589,0,0,0,[],[]⟩
 else (if j < 397 then ⟨1949100920,-40992633234,-19964563472,1236694143,0,39678589,8764447085,0,0,[],[]⟩
 else ⟨11363185818,-105448162797,0,59933531,0,39678589,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨2028458098,-37855194501,-19875286648,1236694143,0,39678589,6540966116,0,0,[],[]⟩
 else (if j < 404 then ⟨11442542995,-47320238610,0,59933531,0,39678589,0,0,0,[],[]⟩
 else ⟨2107815275,-34717755769,-19786009824,1236694143,0,39678589,4699745342,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨11521900173,-27891359096,0,59933531,0,39678589,0,0,0,[],[]⟩
 else ⟨2187172452,-31580317037,-19696732999,1236694143,0,39678589,3240784762,0,0,[(10,254172935)],[]⟩)
 else (if j < 412 then ⟨11601257350,-18137240750,0,59933531,0,39678589,0,0,0,[],[]⟩
 else (if j < 413 then ⟨1507043624,-18641757781,-15947287626,749244376,487449767,39678589,2970551182,0,0,[(10,171698258)],[]⟩
 else ⟨11680614527,-12253026872,0,59933531,0,39678589,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨6245484944,-16549911768,-15867930449,749244376,487449767,39678589,2935152713,0,0,[(2,72936998),(10,149175140)],[]⟩
 else ⟨11759971704,-8303765227,0,59933531,0,39678589,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-8358587499,-14949917812,329916646,906777497,39678589,2530658207,0,0,[(10,323557914)],[]⟩
 else (if j < 452 then ⟨0,-5460190573,0,59933531,0,39678589,0,0,0,[],[]⟩
 else ⟨1829233858,-44162256664,-20803632907,1236694143,0,39678589,13229212808,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨11243318756,-99851969572,0,59933531,0,39678589,0,0,0,[],[]⟩
 else ⟨1908591035,-40965401235,-20714356083,1236694143,0,39678589,9377558996,0,0,[],[]⟩)
 else (if j < 460 then ⟨11322675933,-44621754117,0,59933531,0,39678589,0,0,0,[],[]⟩
 else (if j < 461 then ⟨1987948213,-37827962503,-20625079259,1236694143,0,39678589,6131579825,0,0,[],[]⟩
 else ⟨11402033110,-26158777513,0,59933531,0,39678589,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨2542638963,-33264523050,-20060468861,1177277447,59416697,39678589,3782417109,0,0,[],[]⟩
 else ⟨11481390288,-16887610623,0,59933531,0,39678589,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨6033034508,-20687312109,-16786357062,750897651,485796493,39678589,4268113422,0,0,[],[]⟩
 else (if j < 472 then ⟨11560747465,-11293167618,0,59933531,0,39678589,0,0,0,[],[]⟩
 else ⟨6125617882,-18562400604,-16703693335,749244376,487449767,39678589,3122547558,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨11640104642,-7537086556,0,59933531,0,39678589,0,0,0,[],[]⟩
 else ⟨9546370702,-9767251166,-15788987247,331569921,905124223,39678589,3309745866,0,0,[],[]⟩)
 else (if j < 480 then ⟨-6645962104,-2207866043,0,59933531,0,39678589,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-7028184299,-15709630070,331569921,692758912,39678589,2245841336,0,0,[(9,309575037)],[]⟩
 else ⟨0,-2003331441,0,0,59933531,39678589,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-14402240048,-17024842568,0,0,0,1236694143,0,0,[],[]⟩
 else ⟨-18378220375,-104663089710,0,3757562187,0,39678589,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-11257509797,-16945485391,0,0,0,1236694143,0,0,[],[]⟩
 else (if j < 520 then ⟨11761634297,-23507215121,0,0,0,39678589,0,0,0,[],[]⟩
 else ⟨0,-8405315075,-16866128214,0,0,0,1236694143,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨11840991474,-14828877827,0,0,0,39678589,0,0,0,[],[]⟩
 else ⟨0,-5945132590,-16786771037,0,0,0,1236694143,0,0,[],[]⟩)
 else (if j < 528 then ⟨11920348651,-9590132579,0,0,0,39678589,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-4281064461,-16707413860,0,0,0,1236694143,0,0,[],[]⟩
 else ⟨11999705828,-6071183355,0,0,0,39678589,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-2575553676,-16628056682,0,0,0,1236694143,0,0,[],[]⟩
 else ⟨7610088886,-2258124967,0,0,0,39678589,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-1446491192,-16548699505,0,0,0,1236694143,0,0,[],[]⟩
 else (if j < 540 then ⟨8287088515,-1129062484,0,0,0,39678589,0,0,0,[],[]⟩
 else ⟨0,-317428709,-16469342328,0,0,0,1236694143,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-100458412,0,0,0,39678589,0,0,0,[],[]⟩
 else ⟨-25380066504,-125467741264,0,4627729217,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-11230277798,-17705197649,0,0,0,1236694143,0,0,[],[]⟩
 else (if j < 580 then ⟨9428934665,-18081953858,0,286523718,0,0,0,0,0,[],[]⟩
 else ⟨0,-8325957898,-17625840472,0,0,0,1236694143,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨11185775579,-8087886367,0,0,0,39678589,0,0,0,[],[]⟩
 else ⟨0,-5865775413,-17546483295,0,0,0,1236694143,0,0,[],[]⟩)
 else (if j < 588 then ⟨11169229333,-5627703881,0,0,368336472,39678589,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-4201707284,-17467126117,0,0,0,1236694143,0,0,[],[]⟩
 else ⟨11736120313,-3963635752,0,0,481819168,39678589,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-2496196499,-17387768940,0,0,0,1236694143,0,0,[],[]⟩
 else ⟨11815477490,-2608026736,0,0,612328095,39678589,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-1367134015,-17308411763,0,0,0,1236694143,0,0,[],[]⟩
 else (if j < 600 then ⟨11894834667,-1304013368,0,0,612328095,39678589,0,0,0,[],[]⟩
 else ⟨0,-238071532,-17229054586,0,0,0,1236694143,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,524852653,39678589,0,0,0,[],[]⟩
 else ⟨15742325246,-10849139525,0,0,0,0,0,0,0,[],[⟨1,2,122,745880098⟩]⟩)
 else (if j < 641 then ⟨0,-8246600721,-18385552730,0,0,0,1236694143,0,0,[],[]⟩
 else (if j < 644 then ⟨14712763720,-7605574195,0,0,0,0,0,0,0,[],[⟨1,2,122,624436021⟩]⟩
 else ⟨0,-5970108465,-18306195553,0,0,0,1236694143,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨12700814573,-5405836849,0,0,0,9919647,0,0,0,[],[⟨2,1,286,287161897⟩]⟩
 else ⟨0,-4156553470,-18226838375,0,0,0,1236694143,0,0,[],[]⟩)
 else (if j < 652 then ⟨12154817924,-3563314308,0,0,0,39678589,0,0,0,[],[⟨2,1,286,277103565⟩]⟩
 else (if j < 653 then ⟨0,-2691678470,-18147481198,0,0,0,1236694143,0,0,[],[]⟩
 else ⟨12234175101,-2098439307,0,0,0,39678589,0,0,0,[],[⟨2,1,286,277103565⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1532454490,-18068124021,0,0,0,1236694143,0,0,[],[]⟩
 else ⟨10422703974,-1006878559,0,0,0,39678589,0,0,0,[],[⟨2,1,286,307453939⟩]⟩)
 else (if j < 661 then ⟨0,-606178945,-17988766844,0,0,0,1236694143,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1028568634,0,0,0,39678589,0,0,0,[],[⟨2,1,286,396177738⟩]⟩
 else ⟨12997197776,-11007034532,0,0,0,0,0,0,0,[],[⟨1,1,162,1100703453⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨13600222815,-7758291903,0,0,0,0,0,0,0,[],[⟨1,2,156,201239783⟩,⟨1,1,162,768546704⟩]⟩
 else ⟨13257742944,-5701128600,0,0,0,0,0,0,0,[],[⟨1,1,162,950188100⟩]⟩)
 else (if j < 717 then ⟨12454944951,-4208574938,0,0,0,39678589,0,0,0,[],[⟨1,1,162,905896401⟩]⟩
 else (if j < 721 then ⟨7105314935,-3555710295,0,0,1006244418,39678589,0,0,0,[],[]⟩
 else ⟨0,-4213026061,0,0,1190412654,39678589,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨11674665345,-11007034532,0,0,0,0,0,0,0,[],[⟨1,2,186,1100703453⟩]⟩
 else (if j < 769 then ⟨11445488388,-10348298294,0,0,0,0,0,0,0,[],[⟨1,2,186,1254970520⟩]⟩
 else ⟨11519885742,-8715546246,0,0,0,0,0,0,0,[],[⟨1,2,186,1257450432⟩]⟩))
 else (if j < 777 then ⟨7328213663,-8646683717,0,0,0,0,0,0,0,[],[⟨1,2,186,1500338587⟩]⟩
 else (if j < 781 then ⟨-362206921,-7975747956,0,0,0,0,0,0,0,[],[⟨1,2,186,1598427715⟩]⟩
 else ⟨0,-7676050593,0,0,0,13615999,0,0,0,[],[⟨1,2,186,1555103367⟩]⟩))))))))

def small35_clean48 : Book := ⟨35,true,false,-152425266369,-154173926944,-71794072341,-2571488289,15872838656,-1343752049291,39678589,59933531,⟨113,16,9,1,0,0,0,0⟩,small35_clean48Rates⟩
def small35_clean48Root : AcrossRates := ⟨0,0,0,0,-12948649633,12948649633,1,52⟩

theorem small35_clean48_upper : weightedUpper small35_clean48 = -10997936688 := by decide +kernel

theorem small35_clean48_private : PrivOK small35_clean48 := by
  have a : groups.all (fun p => (small35_clean48.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def small35_clean48Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem small35_clean48Test0 : small35_clean48Keys0.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem small35_clean48Test2 : small35_clean48Keys2.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem small35_clean48Test4 : small35_clean48Keys4.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem small35_clean48Test6 : small35_clean48Keys6.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem small35_clean48Test8 : small35_clean48Keys8.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem small35_clean48Test10 : small35_clean48Keys10.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem small35_clean48Test12 : small35_clean48Keys12.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem small35_clean48Test14 : small35_clean48Keys14.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem small35_clean48Test16 : small35_clean48Keys16.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem small35_clean48Test18 : small35_clean48Keys18.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem small35_clean48Test20 : small35_clean48Keys20.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem small35_clean48Test22 : small35_clean48Keys22.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem small35_clean48Test24 : small35_clean48Keys24.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem small35_clean48Test26 : small35_clean48Keys26.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem small35_clean48Test28 : small35_clean48Keys28.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem small35_clean48Test30 : small35_clean48Keys30.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem small35_clean48Test32 : small35_clean48Keys32.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem small35_clean48Test34 : small35_clean48Keys34.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem small35_clean48Test36 : small35_clean48Keys36.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem small35_clean48Test38 : small35_clean48Keys38.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem small35_clean48Test40 : small35_clean48Keys40.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem small35_clean48Test42 : small35_clean48Keys42.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem small35_clean48Test44 : small35_clean48Keys44.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem small35_clean48Test46 : small35_clean48Keys46.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem small35_clean48Test48 : small35_clean48Keys48.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem small35_clean48Test50 : small35_clean48Keys50.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem small35_clean48Test52 : small35_clean48Keys52.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem small35_clean48Test54 : small35_clean48Keys54.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem small35_clean48Test56 : small35_clean48Keys56.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem small35_clean48Test58 : small35_clean48Keys58.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem small35_clean48Test60 : small35_clean48Keys60.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem small35_clean48Test62 : small35_clean48Keys62.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem small35_clean48Test64 : small35_clean48Keys64.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem small35_clean48Test66 : small35_clean48Keys66.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem small35_clean48Test68 : small35_clean48Keys68.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem small35_clean48Test70 : small35_clean48Keys70.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem small35_clean48Test72 : small35_clean48Keys72.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem small35_clean48Test74 : small35_clean48Keys74.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem small35_clean48Test76 : small35_clean48Keys76.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem small35_clean48Test78 : small35_clean48Keys78.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem small35_clean48Test80 : small35_clean48Keys80.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem small35_clean48Test82 : small35_clean48Keys82.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem small35_clean48Test84 : small35_clean48Keys84.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem small35_clean48Test86 : small35_clean48Keys86.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem small35_clean48Test88 : small35_clean48Keys88.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem small35_clean48Test90 : small35_clean48Keys90.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem small35_clean48Test92 : small35_clean48Keys92.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem small35_clean48Test94 : small35_clean48Keys94.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem small35_clean48Test96 : small35_clean48Keys96.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem small35_clean48Test98 : small35_clean48Keys98.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem small35_clean48Test100 : small35_clean48Keys100.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem small35_clean48Test102 : small35_clean48Keys102.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem small35_clean48Test104 : small35_clean48Keys104.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem small35_clean48Test106 : small35_clean48Keys106.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem small35_clean48Test108 : small35_clean48Keys108.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem small35_clean48Test110 : small35_clean48Keys110.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem small35_clean48Test112 : small35_clean48Keys112.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem small35_clean48Test114 : small35_clean48Keys114.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem small35_clean48Test116 : small35_clean48Keys116.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem small35_clean48Test118 : small35_clean48Keys118.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem small35_clean48Test120 : small35_clean48Keys120.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem small35_clean48Test122 : small35_clean48Keys122.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem small35_clean48Test124 : small35_clean48Keys124.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem small35_clean48Test126 : small35_clean48Keys126.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem small35_clean48Test128 : small35_clean48Keys128.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem small35_clean48Test130 : small35_clean48Keys130.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem small35_clean48Test132 : small35_clean48Keys132.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem small35_clean48Test134 : small35_clean48Keys134.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem small35_clean48Test136 : small35_clean48Keys136.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem small35_clean48Test138 : small35_clean48Keys138.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem small35_clean48Test140 : small35_clean48Keys140.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem small35_clean48Test142 : small35_clean48Keys142.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem small35_clean48Test144 : small35_clean48Keys144.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem small35_clean48Test146 : small35_clean48Keys146.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem small35_clean48Test148 : small35_clean48Keys148.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem small35_clean48Test150 : small35_clean48Keys150.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem small35_clean48Test152 : small35_clean48Keys152.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem small35_clean48Test154 : small35_clean48Keys154.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem small35_clean48Test156 : small35_clean48Keys156.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem small35_clean48Test158 : small35_clean48Keys158.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel
private def small35_clean48Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem small35_clean48Test160 : small35_clean48Keys160.all (cleanTest small35_clean48 small35_clean48Root) = true := by decide +kernel

theorem small35_clean48_checked : CleanChecked small35_clean48 small35_clean48Root := by
  apply clean_of_test
  rw [show groups = small35_clean48Keys0 ++ small35_clean48Keys2 ++ small35_clean48Keys4 ++ small35_clean48Keys6 ++ small35_clean48Keys8 ++ small35_clean48Keys10 ++ small35_clean48Keys12 ++ small35_clean48Keys14 ++ small35_clean48Keys16 ++ small35_clean48Keys18 ++ small35_clean48Keys20 ++ small35_clean48Keys22 ++ small35_clean48Keys24 ++ small35_clean48Keys26 ++ small35_clean48Keys28 ++ small35_clean48Keys30 ++ small35_clean48Keys32 ++ small35_clean48Keys34 ++ small35_clean48Keys36 ++ small35_clean48Keys38 ++ small35_clean48Keys40 ++ small35_clean48Keys42 ++ small35_clean48Keys44 ++ small35_clean48Keys46 ++ small35_clean48Keys48 ++ small35_clean48Keys50 ++ small35_clean48Keys52 ++ small35_clean48Keys54 ++ small35_clean48Keys56 ++ small35_clean48Keys58 ++ small35_clean48Keys60 ++ small35_clean48Keys62 ++ small35_clean48Keys64 ++ small35_clean48Keys66 ++ small35_clean48Keys68 ++ small35_clean48Keys70 ++ small35_clean48Keys72 ++ small35_clean48Keys74 ++ small35_clean48Keys76 ++ small35_clean48Keys78 ++ small35_clean48Keys80 ++ small35_clean48Keys82 ++ small35_clean48Keys84 ++ small35_clean48Keys86 ++ small35_clean48Keys88 ++ small35_clean48Keys90 ++ small35_clean48Keys92 ++ small35_clean48Keys94 ++ small35_clean48Keys96 ++ small35_clean48Keys98 ++ small35_clean48Keys100 ++ small35_clean48Keys102 ++ small35_clean48Keys104 ++ small35_clean48Keys106 ++ small35_clean48Keys108 ++ small35_clean48Keys110 ++ small35_clean48Keys112 ++ small35_clean48Keys114 ++ small35_clean48Keys116 ++ small35_clean48Keys118 ++ small35_clean48Keys120 ++ small35_clean48Keys122 ++ small35_clean48Keys124 ++ small35_clean48Keys126 ++ small35_clean48Keys128 ++ small35_clean48Keys130 ++ small35_clean48Keys132 ++ small35_clean48Keys134 ++ small35_clean48Keys136 ++ small35_clean48Keys138 ++ small35_clean48Keys140 ++ small35_clean48Keys142 ++ small35_clean48Keys144 ++ small35_clean48Keys146 ++ small35_clean48Keys148 ++ small35_clean48Keys150 ++ small35_clean48Keys152 ++ small35_clean48Keys154 ++ small35_clean48Keys156 ++ small35_clean48Keys158 ++ small35_clean48Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, small35_clean48Test0, small35_clean48Test2, small35_clean48Test4, small35_clean48Test6, small35_clean48Test8, small35_clean48Test10, small35_clean48Test12, small35_clean48Test14, small35_clean48Test16, small35_clean48Test18, small35_clean48Test20, small35_clean48Test22, small35_clean48Test24, small35_clean48Test26, small35_clean48Test28, small35_clean48Test30, small35_clean48Test32, small35_clean48Test34, small35_clean48Test36, small35_clean48Test38, small35_clean48Test40, small35_clean48Test42, small35_clean48Test44, small35_clean48Test46, small35_clean48Test48, small35_clean48Test50, small35_clean48Test52, small35_clean48Test54, small35_clean48Test56, small35_clean48Test58, small35_clean48Test60, small35_clean48Test62, small35_clean48Test64, small35_clean48Test66, small35_clean48Test68, small35_clean48Test70, small35_clean48Test72, small35_clean48Test74, small35_clean48Test76, small35_clean48Test78, small35_clean48Test80, small35_clean48Test82, small35_clean48Test84, small35_clean48Test86, small35_clean48Test88, small35_clean48Test90, small35_clean48Test92, small35_clean48Test94, small35_clean48Test96, small35_clean48Test98, small35_clean48Test100, small35_clean48Test102, small35_clean48Test104, small35_clean48Test106, small35_clean48Test108, small35_clean48Test110, small35_clean48Test112, small35_clean48Test114, small35_clean48Test116, small35_clean48Test118, small35_clean48Test120, small35_clean48Test122, small35_clean48Test124, small35_clean48Test126, small35_clean48Test128, small35_clean48Test130, small35_clean48Test132, small35_clean48Test134, small35_clean48Test136, small35_clean48Test138, small35_clean48Test140, small35_clean48Test142, small35_clean48Test144, small35_clean48Test146, small35_clean48Test148, small35_clean48Test150, small35_clean48Test152, small35_clean48Test154, small35_clean48Test156, small35_clean48Test158, small35_clean48Test160]

end Erdos151.Order67.Master
