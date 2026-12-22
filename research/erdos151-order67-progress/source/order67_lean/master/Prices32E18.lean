import order67_lean.master.AcrossCheck

/-! Integer prices for H = 32, with 18 ≤ E ≤ 20. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p32_e18Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,2730668401,0,2831142727,0,0,[(10,2809167009)],[]⟩
 else ⟨0,0,0,0,13409206463,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,100474326,2730668401,0,2831142727,0,602845957,[(10,3572100192)],[]⟩
 else (if j < 57 then ⟨0,0,-5461336801,0,2730668401,0,2831142727,0,0,[(9,3434051390)],[]⟩
 else ⟨-1199934230987,0,0,0,2730668401,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-66982884,0,-5662285454,33491442,2730668401,0,2831142727,0,0,[(9,3463821561)],[]⟩
 else ⟨0,-190575183391,0,0,2730668401,0,2831142727,0,0,[(11,2809167009)],[]⟩)
 else (if j < 62 then ⟨0,-1256287853286,0,0,2730668401,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-191965545367,-200948652,77242332,2730668401,0,2831142727,0,463453992,[(9,3608805383)],[]⟩
 else ⟨-5461336801,0,-10922673603,0,2730668401,0,2831142727,0,0,[(8,3135897480)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-516507794989,0,0,0,2730668401,0,0,0,0,[],[]⟩
 else ⟨-5461336801,0,-11324570907,0,2730668401,0,2831142727,0,0,[(8,3261490388)],[]⟩)
 else (if j < 117 then ⟨0,-200188393701,-5461336801,0,2730668401,0,2831142727,0,0,[(8,3386506060)],[]⟩
 else (if j < 118 then ⟨-200948652,-1096107443112,0,50237163,2730668401,0,0,0,0,[],[]⟩
 else ⟨-602845957,-202197880224,-5863234106,100474326,2730668401,0,3278585009,0,602845957,[(8,3311150315)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-188620289330,0,0,2730668401,0,6678765370,0,0,[],[]⟩
 else ⟨0,-579800596775,0,0,2730668401,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-189773875571,-401897305,64088125,2730668401,0,2831142727,0,384528747,[(8,3634531298)],[]⟩
 else (if j < 169 then ⟨-11123622255,0,-16584959056,0,2730668401,0,2831142727,0,0,[(6,195323236),(7,2613843773)],[]⟩
 else ⟨-288698982990,0,0,0,2730668401,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-11123622255,0,-16986856361,0,2730668401,0,2831142727,40457632677,0,[(7,8704460252)],[]⟩
 else ⟨-5528319685,-212558616412,-10922673603,0,2730668401,0,2831142727,0,0,[(7,3038966544)],[]⟩)
 else (if j < 174 then ⟨-361885156916,-212558616412,0,0,2730668401,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-5528319685,-212742819343,-11525519560,8372861,2730668401,0,3408488982,0,50237163,[(7,3192070279)],[]⟩
 else ⟨-66982884,-199141367306,-5461336801,0,2730668401,0,2831142727,0,0,[(7,3325376349)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-334914421,-503112998548,0,66982884,2730668401,0,0,0,0,[],[]⟩
 else ⟨-66982884,-199509773168,-6064182758,16745721,2730668401,0,2887931599,0,0,[(7,3459342117)],[]⟩)
 else (if j < 181 then ⟨0,-187166373393,0,0,2730668401,0,6333895414,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-358930964263,0,0,2730668401,0,0,0,0,[],[]⟩
 else ⟨0,-188573013959,-602845957,100474326,2730668401,0,2831142727,0,602845957,[(7,3452099799)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-16785907709,0,-22247244510,0,2730668401,0,2870207374,0,0,[(5,2770102362)],[]⟩
 else ⟨-174794576990,0,0,0,2730668401,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-16785907709,0,-22649141815,0,2730668401,0,5247810115,0,0,[(6,2475875845)],[]⟩
 else (if j < 229 then ⟨-11123622255,-223418448522,-16584959056,0,2730668401,0,3031237770,0,0,[(6,2609071965)],[]⟩
 else ⟨-184310340067,-223418448522,0,0,2730668401,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-11123622255,-223418448522,-17187805014,0,2730668401,0,4132107414,0,0,[(6,2810020618)],[]⟩
 else ⟨-5595302570,-212558616412,-11123622255,0,2730668401,0,5320297676,0,0,[(6,2943216738)],[]⟩)
 else (if j < 234 then ⟨-5595302570,-421165012172,0,16745721,2730668401,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-5595302570,-212927022275,-11726468212,16745721,2730668401,0,2831142727,20757055879,100474326,[(6,6559019447)],[]⟩
 else ⟨-133965768,-199141367306,-5662285454,0,2730668401,0,5239847023,0,0,[(6,3200541164)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-200948652,-310163613864,0,33491442,2730668401,0,0,0,0,[],[]⟩
 else ⟨-602845957,-201351802482,-6265131411,100474326,2730668401,0,2831142727,9774109971,602845957,[(6,4796483744)],[]⟩)
 else (if j < 241 then ⟨0,-186766763640,-200948652,0,2730668401,0,5414640779,0,0,[(6,3237414898)],[]⟩
 else (if j < 242 then ⟨0,-251965737751,0,0,2730668401,0,0,0,0,[],[]⟩
 else ⟨0,-188037652442,-803794610,84644049,2730668401,0,2831142727,0,507864292,[(6,3240860771)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-22448193162,0,-27909529964,0,2730668401,0,3582265288,0,0,[(4,2058044448)],[]⟩
 else ⟨-106451933391,0,0,0,2730668401,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-16785907709,-235657463456,-22247244510,0,2730668401,0,3266584168,0,0,[(4,2509024443)],[]⟩
 else (if j < 288 then ⟨-16785907709,-549226376366,0,0,2730668401,0,0,0,0,[],[]⟩
 else ⟨-11324570907,-224222243131,-16986856361,0,2831142727,0,2831142727,0,0,[(4,1803919983),(5,1005247026)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-84547816802,-223418448522,0,0,2730668401,0,0,0,0,[],[]⟩
 else ⟨-5662285454,-213161462369,-11324570907,0,2831142727,0,2831142727,0,0,[(5,2809167009)],[]⟩)
 else (if j < 294 then ⟨-5662285454,-257755372264,0,0,2730668401,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-6265131411,-214769051588,-11927416865,100474326,2730668401,0,3168972989,11326908991,602845957,[(10,2471336747)],[]⟩
 else ⟨-442087035,-200025541376,-5863234106,40189730,2730668401,0,3012604204,0,241138383,[(4,55998882),(5,2695586307)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-72135558723,-199141367306,0,0,2730668401,0,0,0,0,[],[]⟩
 else ⟨-803794610,-201351802482,-6466080063,100474326,2730668401,0,2831142727,14028035453,602845957,[(10,2809167009)],[]⟩)
 else (if j < 301 then ⟨0,-186929810114,-401897305,40189730,2730668401,0,2831142727,0,0,[(3,1427018200),(4,1765546884)],[]⟩
 else (if j < 302 then ⟨0,-190562273639,0,0,2730668401,0,0,0,0,[],[]⟩
 else ⟨0,-188135502028,-1004743262,100474326,2730668401,0,2831142727,16266151188,602845957,[(10,2809167009)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨79243104943,0,-78628255612,4535928681,1104381055,2730668401,5640309736,0,0,[],[]⟩
 else ⟨-26979480148,0,0,100474326,0,2730668401,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨87449521635,-145181638573,-69735568947,4192793695,1447516041,2730668401,4200594930,0,0,[(3,1439714806)],[]⟩
 else (if j < 344 then ⟨103193794570,-751900639420,0,100474326,0,2730668401,0,0,0,[],[]⟩
 else ⟨93741337606,-134138153068,-63236133184,4088983799,1551325937,2730668401,4079050252,0,0,[(4,1561259483)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨108655131371,-369853144169,0,100474326,0,2730668401,0,0,0,[],[]⟩
 else ⟨107185682756,-107001476907,-49791788033,3091107755,2549201981,2730668401,5789248441,0,0,[(4,4329803179)],[]⟩)
 else (if j < 352 then ⟨114116468172,-233330972633,0,100474326,0,2730668401,0,0,0,[],[]⟩
 else (if j < 353 then ⟨114652226049,-91796084928,-42325244741,2840456944,2799852792,2730668401,5088978474,0,0,[(4,4790608755)],[]⟩
 else ⟨119577804974,-162339218464,0,100474326,0,2730668401,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨121947274517,-76182775608,-34772717009,2611242985,2900327118,2730668401,4240565332,0,0,[(4,4990045093)],[]⟩
 else ⟨125039141775,-117559631243,0,100474326,0,2730668401,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-62652621239,-28493840801,2442326363,3168470986,2730668401,2831142727,0,0,[(3,2809167009)],[]⟩
 else (if j < 392 then ⟨0,-84211555391,0,0,100474326,2730668401,0,0,0,[],[]⟩
 else ⟨124291611917,0,-85786259009,3673487578,1727497068,0,5640309736,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨13386689810,0,0,100474326,0,2730668401,0,0,0,[],[]⟩
 else (if j < 397 then ⟨104434384943,-145774171679,-72421027278,3697410614,1942899122,1570448718,9338242313,0,0,[],[]⟩
 else ⟨154175623178,-625753719858,0,100474326,0,260089472,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨94970023975,-131350246737,-62007446815,3242683470,2397626266,2730668401,6674113150,0,0,[(8,1121142252)],[]⟩
 else (if j < 404 then ⟨103193794570,-292125037261,0,100474326,0,2730668401,0,0,0,[],[]⟩
 else ⟨101643966494,-117417718573,-55333504296,3091107755,2549201981,2730668401,5214254877,0,0,[(3,3860103169)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨108655131371,-192998300976,0,100474326,0,2730668401,0,0,0,[],[]⟩
 else ⟨108628233021,-102955465676,-48349237769,2900741539,2739568196,2730668401,4691445187,0,0,[(3,4394131143)],[]⟩)
 else (if j < 412 then ⟨114116468172,-136555177994,0,100474326,0,2730668401,0,0,0,[],[]⟩
 else (if j < 413 then ⟨116727076098,-86981118313,-39791966775,2571053255,2840042523,2730668401,2959369116,0,0,[(3,4727029144)],[]⟩
 else ⟨119577804974,-100504769485,0,100474326,0,2730668401,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨121158495843,-76507905949,-35818974947,2699792887,2940516849,2730668401,2831142727,0,0,[(2,5325962955),(3,1009772870)],[]⟩
 else ⟨125039141775,-74650718211,0,100474326,0,2730668401,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-61786948199,-28129537143,2361934162,3278375574,2730668401,2831142727,0,0,[(2,7234398965)],[]⟩
 else (if j < 452 then ⟨0,-53245223170,0,0,100474326,2730668401,0,0,0,[],[]⟩
 else ⟨127657665322,-149522998273,-82707807312,3242683470,2397626266,0,10461366532,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-92328641076,-808780089276,0,30740971769,0,0,0,0,0,[],[]⟩
 else ⟨137624389197,-105463973135,-59374886999,1907207017,3733102718,386151534,7812020046,0,0,[(2,269679555)],[]⟩)
 else (if j < 460 then ⟨153452208030,-232681926146,0,100474326,0,300279203,0,0,0,[],[]⟩
 else (if j < 461 then ⟨129847652850,-96952354771,-53712601545,1907207017,3733102718,1213531106,4356783271,0,0,[(2,2826398690)],[]⟩
 else ⟨148370482983,-142657659328,0,100474326,0,827432295,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨127038083522,-90311202945,-48050316092,1907207017,3733102718,1730462739,2831142727,0,0,[(2,4180097159)],[]⟩
 else ⟨108655131371,-108190789716,0,100474326,0,2730668401,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨126378325473,-82908013225,-42412107731,1911219866,3729089869,2111024743,2831142727,0,0,[(2,4503691857)],[]⟩
 else (if j < 472 then ⟨114116468172,-84825155105,0,100474326,0,2730668401,0,0,0,[],[]⟩
 else ⟨131935970646,-71131475630,-36725745184,1907207017,3733102718,2107011894,2831142727,0,0,[(2,4066162547)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨119577804974,-65064453071,0,100474326,0,2730668401,0,0,0,[],[]⟩
 else ⟨131564242331,-64565500036,-31666305688,2007681344,3632628392,2376415583,3324948560,0,0,[(2,3601798592)],[]⟩)
 else (if j < 480 then ⟨125039141775,-47580117777,0,0,100474326,2730668401,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-62763296133,-28896814560,2465744058,3174565678,2730668401,4693449850,0,0,[(2,3113814290)],[]⟩
 else ⟨0,-35512915936,0,100474326,0,2730668401,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-81975961239,-64233377843,0,0,0,5640309736,0,0,[],[]⟩
 else ⟨25834107650,-454050704717,0,15960580746,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-69957873290,-58772041042,0,0,0,5640309736,0,0,[],[]⟩
 else (if j < 520 then ⟨158980090420,-109546860601,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-57939785340,-53310704240,0,0,0,5640309736,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨164441427221,-70229206484,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-45921697391,-47849367439,0,0,0,5640309736,0,0,[],[]⟩)
 else (if j < 528 then ⟨108655131371,-62316668102,0,0,0,2730668401,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-36024212346,-42388030638,0,0,0,5640309736,0,0,[],[]⟩
 else ⟨114116468172,-50471248269,0,42245377,0,2730668401,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-23801110501,-36926693836,0,0,0,5640309736,0,0,[],[]⟩
 else ⟨118851159968,-38250515723,0,0,0,2730668401,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-12996631255,-31465357035,0,0,0,5640309736,0,0,[],[]⟩
 else (if j < 540 then ⟨108191316487,-26452236950,0,0,0,2730668401,0,0,0,[],[]⟩
 else ⟨0,-2792510183,-26004020234,0,0,0,5640309736,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-19644652012,0,0,0,2730668401,0,0,0,[],[]⟩
 else ⟨42329200754,-404324287021,0,13888646675,3102660882,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-69220404812,-58972989694,0,0,0,5640309736,0,0,[],[]⟩
 else (if j < 580 then ⟨148168916792,-88386505615,0,1341349271,3129502790,0,0,0,0,[],[]⟩
 else ⟨0,-57202316863,-53511652893,0,0,0,5640309736,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨162128723269,-49026624748,0,0,3936253810,139520281,0,0,0,[],[]⟩
 else ⟨0,-45245979941,-48050316092,0,0,0,5640309736,0,0,[],[]⟩)
 else (if j < 588 then ⟨151255005921,-43587877470,0,235789896,3724966341,909115009,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-33568553291,-42588979290,0,0,0,5640309736,0,0,[],[]⟩
 else ⟨153481801547,-33496650823,0,158411188,3863390984,1086317809,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-21625043627,-37127642489,0,0,0,5640309736,0,0,[],[]⟩
 else ⟨156878781926,-21376265226,0,0,3883987982,1176461028,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-9814575470,-31666305688,0,0,0,5640309736,0,0,[],[]⟩
 else (if j < 600 then ⟨140376577025,-10590013391,0,0,3834440088,1248748666,0,0,0,[],[]⟩
 else ⟨0,0,-26204968886,0,0,0,5640309736,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-20348234039,0,80962314,2371392136,2730668401,0,0,0,[],[]⟩
 else ⟨159076292793,-84310336779,0,895166947,0,0,0,0,0,[],[⟨2,1,286,2472765624⟩]⟩)
 else (if j < 641 then ⟨0,-56526599412,-53712601545,0,0,0,5640309736,0,0,[],[]⟩
 else (if j < 644 then ⟨171739154902,-52309594580,0,0,0,0,0,0,0,[],[⟨2,1,286,2486162201⟩]⟩
 else ⟨0,-44716131255,-48251264744,0,0,0,5640309736,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨175134946620,-38970966499,0,0,0,109377983,0,0,0,[],[⟨2,1,286,2380996415⟩]⟩
 else ⟨0,-32905663098,-42789927943,0,0,0,5640309736,0,0,[],[]⟩)
 else (if j < 652 then ⟨162215614360,-29228224874,0,0,0,964292823,0,0,0,[],[⟨2,1,286,1953538995⟩]⟩
 else (if j < 653 then ⟨0,-21095194941,-37328591141,0,0,0,5640309736,0,0,[],[]⟩
 else ⟨169561341807,-19485483249,0,0,0,876646746,0,0,0,[],[⟨2,1,286,1997362033⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-9284726785,-31867254340,0,0,0,5640309736,0,0,[],[]⟩
 else ⟨145098769453,-7095712649,0,0,0,1013612255,0,0,0,[],[⟨2,1,286,1786920716⟩]⟩)
 else (if j < 661 then ⟨0,0,-26405917539,0,0,0,5640309736,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-700286623,0,0,0,1227829528,0,0,0,[],[⟨1,1,136,3255814263⟩]⟩
 else ⟨171026837305,-48713708123,0,0,1397811983,0,0,0,0,[],[⟨1,1,162,3473558829⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨176689122759,-38970966499,0,0,1196863331,0,0,0,0,[],[⟨1,1,162,3674507482⟩]⟩
 else ⟨177307252783,-29228224874,0,0,3718941045,0,0,0,0,[],[⟨1,1,162,1152429767⟩]⟩)
 else (if j < 717 then ⟨178178605405,-19485483249,0,0,4871370812,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨155726192114,-17838620985,0,0,5606460338,264909417,0,0,0,[],[]⟩
 else ⟨0,-15623260151,0,0,5745480441,462859709,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨164856056514,-61195074671,0,0,0,0,0,0,0,[],[⟨1,2,186,6119507467⟩]⟩
 else (if j < 769 then ⟨165196099324,-57853950536,0,0,0,0,0,0,0,[],[⟨1,2,186,6759669216⟩]⟩
 else ⟨162205657461,-48852813275,0,0,0,0,0,0,0,[],[⟨1,2,186,6833829652⟩]⟩))
 else (if j < 777 then ⟨157998802505,-47863515128,0,115531062,0,0,0,0,0,[],[⟨1,2,186,7455005664⟩]⟩
 else (if j < 781 then ⟨174875325942,-41577295601,0,0,0,0,0,0,0,[],[⟨1,2,186,7597767189⟩]⟩
 else ⟨0,-32621739055,0,0,0,70182819,0,0,0,[],[⟨1,2,186,7331139029⟩]⟩))))))))

def p32_e18 : Book := ⟨32,true,false,1284065656769,-1716378427281,151758981030,602845957,66611051614,7412687937397,2730668401,100474326,⟨127,22,10,1,0,3,0,0⟩,p32_e18Rates⟩
def p32_e18Root : AcrossRates := ⟨1734794872,1074851758,38491769208,-21294141082,-7908551102,44865831198,8,20⟩

theorem p32_e18_upper : weightedUpper p32_e18 = -52743966088 := by decide +kernel

theorem p32_e18_private : PrivOK p32_e18 := by
  have a : groups.all (fun p => (p32_e18.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p32_e18Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p32_e18Test0 : p32_e18Keys0.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p32_e18Test2 : p32_e18Keys2.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p32_e18Test4 : p32_e18Keys4.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p32_e18Test6 : p32_e18Keys6.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p32_e18Test8 : p32_e18Keys8.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p32_e18Test10 : p32_e18Keys10.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p32_e18Test12 : p32_e18Keys12.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p32_e18Test14 : p32_e18Keys14.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p32_e18Test16 : p32_e18Keys16.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p32_e18Test18 : p32_e18Keys18.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p32_e18Test20 : p32_e18Keys20.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p32_e18Test22 : p32_e18Keys22.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p32_e18Test24 : p32_e18Keys24.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p32_e18Test26 : p32_e18Keys26.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p32_e18Test28 : p32_e18Keys28.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p32_e18Test30 : p32_e18Keys30.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p32_e18Test32 : p32_e18Keys32.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p32_e18Test34 : p32_e18Keys34.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p32_e18Test36 : p32_e18Keys36.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p32_e18Test38 : p32_e18Keys38.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p32_e18Test40 : p32_e18Keys40.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p32_e18Test42 : p32_e18Keys42.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p32_e18Test44 : p32_e18Keys44.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p32_e18Test46 : p32_e18Keys46.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p32_e18Test48 : p32_e18Keys48.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p32_e18Test50 : p32_e18Keys50.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p32_e18Test52 : p32_e18Keys52.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p32_e18Test54 : p32_e18Keys54.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p32_e18Test56 : p32_e18Keys56.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p32_e18Test58 : p32_e18Keys58.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p32_e18Test60 : p32_e18Keys60.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p32_e18Test62 : p32_e18Keys62.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p32_e18Test64 : p32_e18Keys64.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p32_e18Test66 : p32_e18Keys66.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p32_e18Test68 : p32_e18Keys68.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p32_e18Test70 : p32_e18Keys70.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p32_e18Test72 : p32_e18Keys72.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p32_e18Test74 : p32_e18Keys74.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p32_e18Test76 : p32_e18Keys76.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p32_e18Test78 : p32_e18Keys78.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p32_e18Test80 : p32_e18Keys80.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p32_e18Test82 : p32_e18Keys82.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p32_e18Test84 : p32_e18Keys84.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p32_e18Test86 : p32_e18Keys86.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p32_e18Test88 : p32_e18Keys88.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p32_e18Test90 : p32_e18Keys90.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p32_e18Test92 : p32_e18Keys92.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p32_e18Test94 : p32_e18Keys94.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p32_e18Test96 : p32_e18Keys96.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p32_e18Test98 : p32_e18Keys98.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p32_e18Test100 : p32_e18Keys100.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p32_e18Test102 : p32_e18Keys102.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p32_e18Test104 : p32_e18Keys104.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p32_e18Test106 : p32_e18Keys106.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p32_e18Test108 : p32_e18Keys108.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p32_e18Test110 : p32_e18Keys110.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p32_e18Test112 : p32_e18Keys112.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p32_e18Test114 : p32_e18Keys114.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p32_e18Test116 : p32_e18Keys116.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p32_e18Test118 : p32_e18Keys118.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p32_e18Test120 : p32_e18Keys120.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p32_e18Test122 : p32_e18Keys122.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p32_e18Test124 : p32_e18Keys124.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p32_e18Test126 : p32_e18Keys126.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p32_e18Test128 : p32_e18Keys128.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p32_e18Test130 : p32_e18Keys130.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p32_e18Test132 : p32_e18Keys132.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p32_e18Test134 : p32_e18Keys134.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p32_e18Test136 : p32_e18Keys136.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p32_e18Test138 : p32_e18Keys138.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p32_e18Test140 : p32_e18Keys140.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p32_e18Test142 : p32_e18Keys142.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p32_e18Test144 : p32_e18Keys144.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p32_e18Test146 : p32_e18Keys146.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p32_e18Test148 : p32_e18Keys148.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p32_e18Test150 : p32_e18Keys150.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p32_e18Test152 : p32_e18Keys152.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p32_e18Test154 : p32_e18Keys154.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p32_e18Test156 : p32_e18Keys156.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p32_e18Test158 : p32_e18Keys158.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel
private def p32_e18Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p32_e18Test160 : p32_e18Keys160.all (acrossTest p32_e18 p32_e18Root) = true := by decide +kernel

theorem p32_e18_checked : AcrossChecked p32_e18 p32_e18Root := by
  apply across_of_test
  rw [show groups = p32_e18Keys0 ++ p32_e18Keys2 ++ p32_e18Keys4 ++ p32_e18Keys6 ++ p32_e18Keys8 ++ p32_e18Keys10 ++ p32_e18Keys12 ++ p32_e18Keys14 ++ p32_e18Keys16 ++ p32_e18Keys18 ++ p32_e18Keys20 ++ p32_e18Keys22 ++ p32_e18Keys24 ++ p32_e18Keys26 ++ p32_e18Keys28 ++ p32_e18Keys30 ++ p32_e18Keys32 ++ p32_e18Keys34 ++ p32_e18Keys36 ++ p32_e18Keys38 ++ p32_e18Keys40 ++ p32_e18Keys42 ++ p32_e18Keys44 ++ p32_e18Keys46 ++ p32_e18Keys48 ++ p32_e18Keys50 ++ p32_e18Keys52 ++ p32_e18Keys54 ++ p32_e18Keys56 ++ p32_e18Keys58 ++ p32_e18Keys60 ++ p32_e18Keys62 ++ p32_e18Keys64 ++ p32_e18Keys66 ++ p32_e18Keys68 ++ p32_e18Keys70 ++ p32_e18Keys72 ++ p32_e18Keys74 ++ p32_e18Keys76 ++ p32_e18Keys78 ++ p32_e18Keys80 ++ p32_e18Keys82 ++ p32_e18Keys84 ++ p32_e18Keys86 ++ p32_e18Keys88 ++ p32_e18Keys90 ++ p32_e18Keys92 ++ p32_e18Keys94 ++ p32_e18Keys96 ++ p32_e18Keys98 ++ p32_e18Keys100 ++ p32_e18Keys102 ++ p32_e18Keys104 ++ p32_e18Keys106 ++ p32_e18Keys108 ++ p32_e18Keys110 ++ p32_e18Keys112 ++ p32_e18Keys114 ++ p32_e18Keys116 ++ p32_e18Keys118 ++ p32_e18Keys120 ++ p32_e18Keys122 ++ p32_e18Keys124 ++ p32_e18Keys126 ++ p32_e18Keys128 ++ p32_e18Keys130 ++ p32_e18Keys132 ++ p32_e18Keys134 ++ p32_e18Keys136 ++ p32_e18Keys138 ++ p32_e18Keys140 ++ p32_e18Keys142 ++ p32_e18Keys144 ++ p32_e18Keys146 ++ p32_e18Keys148 ++ p32_e18Keys150 ++ p32_e18Keys152 ++ p32_e18Keys154 ++ p32_e18Keys156 ++ p32_e18Keys158 ++ p32_e18Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p32_e18Test0, p32_e18Test2, p32_e18Test4, p32_e18Test6, p32_e18Test8, p32_e18Test10, p32_e18Test12, p32_e18Test14, p32_e18Test16, p32_e18Test18, p32_e18Test20, p32_e18Test22, p32_e18Test24, p32_e18Test26, p32_e18Test28, p32_e18Test30, p32_e18Test32, p32_e18Test34, p32_e18Test36, p32_e18Test38, p32_e18Test40, p32_e18Test42, p32_e18Test44, p32_e18Test46, p32_e18Test48, p32_e18Test50, p32_e18Test52, p32_e18Test54, p32_e18Test56, p32_e18Test58, p32_e18Test60, p32_e18Test62, p32_e18Test64, p32_e18Test66, p32_e18Test68, p32_e18Test70, p32_e18Test72, p32_e18Test74, p32_e18Test76, p32_e18Test78, p32_e18Test80, p32_e18Test82, p32_e18Test84, p32_e18Test86, p32_e18Test88, p32_e18Test90, p32_e18Test92, p32_e18Test94, p32_e18Test96, p32_e18Test98, p32_e18Test100, p32_e18Test102, p32_e18Test104, p32_e18Test106, p32_e18Test108, p32_e18Test110, p32_e18Test112, p32_e18Test114, p32_e18Test116, p32_e18Test118, p32_e18Test120, p32_e18Test122, p32_e18Test124, p32_e18Test126, p32_e18Test128, p32_e18Test130, p32_e18Test132, p32_e18Test134, p32_e18Test136, p32_e18Test138, p32_e18Test140, p32_e18Test142, p32_e18Test144, p32_e18Test146, p32_e18Test148, p32_e18Test150, p32_e18Test152, p32_e18Test154, p32_e18Test156, p32_e18Test158, p32_e18Test160]

end Erdos151.Order67.Master
