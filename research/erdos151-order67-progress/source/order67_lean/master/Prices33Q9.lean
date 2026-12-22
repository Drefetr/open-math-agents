import order67_lean.master.AcrossCheck

/-! Integer prices for H = 33 at 20 ≤ E ≤ 20. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_q9Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,12611366092,0,12611366092,0,0,[(10,10927010501)],[]⟩
 else ⟨0,0,0,0,57674105791,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,12611366092,0,12611366092,0,0,[(10,10927010501)],[]⟩
 else (if j < 57 then ⟨0,0,-25222732184,0,12611366092,0,12611366092,0,0,[(8,10260855776)],[]⟩
 else ⟨-5245643045477,0,0,0,12611366092,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-25222732184,0,12611366092,0,12611366092,3599308525,0,[(9,10260855776)],[]⟩
 else ⟨0,-879215194329,0,0,12611366092,0,12611366092,0,0,[(8,12098591685)],[]⟩)
 else (if j < 62 then ⟨0,-5485327104649,0,0,12611366092,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-879215194329,0,0,12611366092,0,12795387597,0,0,[(9,10754303720)],[]⟩
 else ⟨-25222732184,0,-50445464367,0,12611366092,0,13125553024,0,0,[(7,9746668843)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2271502225336,0,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨-25222732184,0,-50445464367,0,12611366092,0,17290552387,0,0,[(8,8528335238)],[]⟩)
 else (if j < 117 then ⟨0,-920132520248,-25222732184,0,12611366092,0,12611366092,0,0,[(7,10983252380)],[]⟩
 else (if j < 118 then ⟨0,-4814688509845,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨0,-1051792818312,-25222732184,0,12611366092,0,12611366092,5204079542,0,[(8,10260855776)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-868696625459,0,0,12611366092,0,30655856168,0,0,[],[]⟩
 else ⟨0,-2543186284508,0,0,12611366092,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-868696625459,0,0,12611366092,0,12934723728,0,0,[(8,10538420244)],[]⟩
 else (if j < 169 then ⟨-50445464367,0,-75668196551,0,12611366092,0,14921393475,0,0,[(6,7950828392)],[]⟩
 else ⟨-1280121951956,0,0,0,12611366092,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-50445464367,0,-75668196551,0,12611366092,0,19632959394,0,0,[(7,6814995765)],[]⟩
 else ⟨-25222732184,-966638725395,-55649543909,0,12611366092,0,12611366092,0,0,[(6,10260855776)],[]⟩)
 else (if j < 174 then ⟨-25222732184,-4093604450673,0,0,12611366092,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-25222732184,-966638725395,-50445464367,0,12611366092,0,16228447358,0,0,[(7,8051579302)],[]⟩
 else ⟨0,-911987076737,-25222732184,0,12611366092,0,12611366092,0,0,[(6,10836189978)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2223866987106,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨0,-911987076737,-25222732184,0,12611366092,0,13804899205,0,0,[(7,9288162839)],[]⟩)
 else (if j < 181 then ⟨0,-858178056589,0,0,12611366092,0,29537386363,0,0,[(7,10260855776)],[]⟩
 else (if j < 182 then ⟨0,-1583806011128,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨0,-858178056589,0,0,12611366092,0,12611366092,0,0,[(7,10260855776)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-75668196551,0,-100890928735,0,12611366092,0,22872221867,0,0,[],[]⟩
 else ⟨-784431815266,0,0,0,12611366092,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-75668196551,0,-100890928735,0,12611366092,0,24464869333,0,0,[(8,3397907350)],[]⟩
 else (if j < 229 then ⟨-50445464367,-1021290374053,-75668196551,0,12611366092,0,15704353155,0,0,[(5,7167868712)],[]⟩
 else ⟨-817373648728,-1021290374053,0,0,12611366092,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-50445464367,-1021290374053,-75668196551,0,12611366092,0,19517150273,0,0,[(6,5973223927)],[]⟩
 else ⟨-25222732184,-966638725395,-50445464367,0,12611366092,0,13973136204,0,0,[(5,8899085664)],[]⟩)
 else (if j < 234 then ⟨-25222732184,-1879324957520,0,0,12611366092,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-25222732184,-966638725395,-50445464367,0,12611366092,0,15907109235,0,0,[(6,7415904720)],[]⟩
 else ⟨0,-911987076737,-25222732184,0,12611366092,0,12611366092,0,0,[(5,10260855776)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1381593146193,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨0,-911987076737,-25222732184,0,12611366092,0,13526310034,4771192122,0,[(6,9345911833)],[]⟩)
 else (if j < 241 then ⟨0,-855750891828,0,0,12611366092,0,24502957353,0,0,[(5,10264880767)],[]⟩
 else (if j < 242 then ⟨0,-1120115874438,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨0,-855750891828,0,0,12611366092,0,12611366092,10240730816,0,[(6,10260855776)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-100890928735,0,-126113660918,0,12611366092,0,22872221867,0,0,[],[]⟩
 else ⟨-487017733252,0,0,0,12611366092,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-75668196551,-1079633204470,-100890928735,0,12611366092,0,17766344531,0,0,[(3,5105877336)],[]⟩
 else (if j < 288 then ⟨-75668196551,-2500099939228,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨-50445464367,-1021290374053,-75668196551,0,12611366092,0,15147071531,0,0,[(3,7991238923)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-375958678832,-1021290374053,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨-25222732184,-966638725395,-50445464367,0,12611366092,0,12611366092,0,0,[(3,10260855776)],[]⟩)
 else (if j < 294 then ⟨-25222732184,-1162565126469,0,0,12611366092,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-25222732184,-966638725395,-50445464367,0,12611366092,0,14316211600,54777535351,0,[(10,8556010268)],[]⟩
 else ⟨0,-911987076737,-25222732184,0,12611366092,0,12611366092,0,0,[(3,10250793296),(5,10062480)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-257876595998,-911987076737,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨0,-911987076737,-25222732184,0,12611366092,0,12611366092,71805865469,0,[(10,10260855776)],[]⟩)
 else (if j < 301 then ⟨0,-854701792424,0,0,12611366092,0,15419573447,0,0,[(3,8286310913),(5,733980735)],[]⟩
 else (if j < 302 then ⟨0,-854701792424,0,0,12611366092,0,0,0,0,[],[]⟩
 else ⟨0,-854701792424,0,0,12611366092,0,12611366092,74079721340,0,[(10,10260855776)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨495446611906,0,-259894458349,13047469320,9824752547,8047610315,22872221867,0,0,[],[]⟩
 else ⟨141705919151,0,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨429148218903,-602086986536,-257798017112,15360098415,7512123453,12611366092,22872221867,0,0,[],[]⟩
 else (if j < 344 then ⟨475651479390,-3270295123591,0,0,0,12611366092,0,0,0,[],[]⟩
 else ⟨457904667440,-545605051592,-228158139487,14918383871,7953837997,12611366092,20550118547,0,0,[(4,2322103320)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨500874211574,-1611656685318,0,0,0,12611366092,0,0,0,[],[]⟩
 else ⟨503241966062,-460106628999,-177792199256,12404063066,10468158802,12611366092,13046499575,0,0,[(4,9825722292)],[]⟩)
 else (if j < 352 then ⟨526096943758,-1020628717771,0,0,0,12611366092,0,0,0,[],[]⟩
 else (if j < 353 then ⟨539724829386,-379998236898,-133330750204,10250793296,12344206537,12611366092,23058738884,0,0,[(4,15053062738)],[]⟩
 else ⟨551319675941,-707170034572,0,0,0,12611366092,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨564947561569,-329532647571,-108108018021,10250793296,12621428571,12611366092,21027208560,0,0,[(4,15196704995)],[]⟩
 else ⟨576542408125,-509005731780,0,0,0,12611366092,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-279067058245,-82885285837,10250793296,12621428571,12611366092,12611366092,0,0,[(2,20808594515),(3,2632015757)],[]⟩
 else (if j < 392 then ⟨0,-368488619190,0,0,0,12611366092,0,0,0,[],[]⟩
 else ⟨598841850531,0,-338045034691,13065443599,9806778268,0,49470982899,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨278062829031,0,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨520404798158,-550197983555,-269624228690,12449226247,10422995620,6786845210,22872221867,0,0,[],[]⟩
 else ⟨728588131505,-2751893274129,0,0,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨541189748663,-491345097664,-218174870075,11397783711,10749787502,7589927834,26032021378,0,0,[],[]⟩
 else (if j < 404 then ⟨652101439159,-1281151725109,0,0,0,5259284435,0,0,0,[],[]⟩
 else ⟨497093991578,-481703762792,-192952137892,11397783711,11058605104,11922333413,20096636409,0,0,[(3,7840279223)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨500874211574,-839304456878,0,0,0,12611366092,0,0,0,[],[]⟩
 else ⟨509914135542,-439506565613,-167729405708,11397783711,11335827139,12611366092,19092486421,0,0,[(3,10710539266)],[]⟩)
 else (if j < 412 then ⟨526096943758,-597121538328,0,0,0,12611366092,0,0,0,[],[]⟩
 else (if j < 413 then ⟨539724829386,-375277091306,-133330750204,10250793296,12621428571,12611366092,18750957259,0,0,[(3,13421702810)],[]⟩
 else ⟨551319675941,-437456027658,0,0,0,12611366092,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨564947561569,-324811501979,-108108018021,10250793296,12621428571,12611366092,13156875961,0,0,[(2,19472726852)],[]⟩
 else ⟨576542408125,-322604776483,0,0,0,12611366092,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-274345912653,-82885285837,10250793296,12621428571,12611366092,12611366092,0,0,[(2,18197187900)],[]⟩
 else (if j < 452 then ⟨0,-233361673592,0,0,0,12611366092,0,0,0,[],[]⟩
 else ⟨603627795111,-584587840762,-342731744613,12467200526,10405021341,0,36961238731,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-425293461587,-3650541568173,0,141082357614,0,0,0,0,0,[],[]⟩
 else ⟨656428420711,-403784028784,-224265981202,5932813396,16939408471,1543575227,29044378495,0,0,[],[]⟩)
 else (if j < 460 then ⟨728588131505,-1023246637064,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨630320208705,-376376116725,-184938301556,5932813396,16939408471,4751759238,19180285195,0,0,[(2,3691936672)],[]⟩
 else ⟨745418068457,-602085789235,0,0,0,524549702,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨633984170311,-341525161263,-159715569373,5932813396,16939408471,6099182400,13306257709,0,0,[(2,8417102943),(4,1148861215)],[]⟩
 else ⟨500874211574,-469128342659,0,0,0,12611366092,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨618906612698,-325792942865,-138187305589,6856430496,16015791371,8070012877,12611366092,0,0,[(2,11526524478)],[]⟩
 else (if j < 472 then ⟨526096943758,-368617230663,0,0,0,12611366092,0,0,0,[],[]⟩
 else ⟨613921708346,-296143375407,-114601787675,7129299541,15706973768,9525820895,14627037281,0,0,[(2,12411538552)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨551319675941,-284313356382,0,0,0,12611366092,0,0,0,[],[]⟩
 else ⟨623318529542,-259778834172,-91436110767,7472142087,15261468763,10248547935,15931417367,0,0,[(2,11823871472)],[]⟩)
 else (if j < 480 then ⟨576542408125,-212318379843,0,0,0,12611366092,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-194392085564,-58824640638,6240685763,15047000012,10101965651,13505160744,0,0,[(2,13296337339)],[]⟩
 else ⟨0,-152016464393,0,0,0,12611366092,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-343816834102,-235383765924,0,0,0,22872221867,0,0,[],[]⟩
 else ⟨55829387239,-2207173021694,0,80942001510,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-293351244775,-210161033740,0,0,0,22872221867,0,0,[],[]⟩
 else (if j < 520 then ⟨728588131505,-500364424710,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-242885655449,-184938301556,0,0,0,22872221867,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨753810863689,-318493394608,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-193393992797,-159715569373,0,0,0,22872221867,0,0,[],[]⟩)
 else (if j < 528 then ⟨500874211574,-279022674127,0,0,0,12611366092,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-155569957636,-134492837189,0,0,0,22872221867,0,0,[],[]⟩
 else ⟨526096943758,-212901527755,0,0,0,12611366092,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-112311338122,-109270105006,0,0,0,22872221867,0,0,[],[]⟩
 else ⟨507605391296,-162435938429,0,0,0,12611366092,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-69052718608,-84047372822,0,0,0,22872221867,0,0,[],[]⟩
 else (if j < 540 then ⟨435476542042,-111970349102,0,0,0,12611366092,0,0,0,[],[]⟩
 else ⟨0,-26659448481,-58824640638,0,0,0,22872221867,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-88747968349,0,0,0,12611366092,0,0,0,[],[]⟩
 else ⟨117319327926,-2022703199634,0,73255758924,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-288630099184,-222169780588,0,0,0,22872221867,0,0,[],[]⟩
 else (if j < 580 then ⟨720195336273,-224973343142,0,0,5062370213,524549702,0,0,0,[],[]⟩
 else ⟨0,-238164509857,-196926923445,0,0,0,22872221867,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨752834984100,-185105645112,0,121984949,9571992584,0,0,0,0,[],[]⟩
 else ⟨0,-187698920531,-171684066302,0,0,0,22872221867,0,0,[],[]⟩)
 else (if j < 588 then ⟨723397834627,-148687996176,0,0,12260594638,2955601271,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-139484259892,-146441209159,0,0,0,22872221867,0,0,[],[]⟩
 else ⟨724979513931,-114771143865,0,0,12975185550,4137653915,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-96225640378,-121198352016,0,0,0,22872221867,0,0,[],[]⟩
 else ⟨738832792115,-72264172339,0,0,13359916470,4706126615,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-52967020864,-95955494873,0,0,0,22872221867,0,0,[],[]⟩
 else (if j < 600 then ⟨680152391235,-44262220226,0,0,13787904469,6310672130,0,0,0,[],[]⟩
 else ⟨0,-9708401349,-70712637731,0,0,0,22872221867,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-63864992103,0,0,9326347346,11315555073,0,0,0,[],[]⟩
 else ⟨783758211961,-309946788229,0,3515526295,0,0,0,0,0,[],[⟨1,2,122,13882381802⟩]⟩)
 else (if j < 641 then ⟨0,-233443364265,-217428510037,0,0,0,22872221867,0,0,[],[]⟩
 else (if j < 644 then ⟨837105154504,-169054650825,0,0,0,0,0,0,0,[],[⟨1,2,122,13882381802⟩]⟩
 else ⟨0,-182977774939,-192185652894,0,0,0,22872221867,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨799009438529,-155495799686,0,0,0,524549702,0,0,0,[],[⟨2,1,286,9456212629⟩]⟩
 else ⟨0,-132512185612,-166942795751,0,0,0,22872221867,0,0,[],[]⟩)
 else (if j < 652 then ⟨741966613639,-116621849765,0,0,0,4414950745,0,0,0,[],[⟨2,1,286,7511012108⟩]⟩
 else (if j < 653 then ⟨0,-82046596286,-141699938608,0,0,0,22872221867,0,0,[],[]⟩
 else ⟨749331327043,-78948277081,0,0,0,5259284435,0,0,0,[],[⟨2,1,286,7187230444⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-36881323120,-116457081465,0,0,0,22872221867,0,0,[],[]⟩
 else ⟨711693263550,-32584953335,0,0,0,5448591026,0,0,0,[],[⟨2,1,286,6703239343⟩]⟩)
 else (if j < 661 then ⟨0,0,-91214224322,0,0,0,22872221867,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-22244938821,0,0,0,8042848872,0,0,0,[],[⟨2,1,286,5434584354⟩]⟩
 else ⟨785619436967,-197270556025,0,0,0,0,0,0,0,[],[⟨1,1,162,19727055603⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨812848843336,-156243371017,0,0,2622797646,0,0,0,0,[],[⟨1,1,162,16907623731⟩]⟩
 else ⟨838445361185,-116621849765,0,0,2342458397,0,0,0,0,[],[⟨1,1,162,17094516564⟩]⟩)
 else (if j < 717 then ⟨778637633376,-82840906918,0,0,2479230257,4072721756,0,0,0,[],[⟨1,1,162,13568372041⟩]⟩
 else (if j < 721 then ⟨757890641135,-61833942506,0,0,19711614470,2799578888,0,0,0,[],[]⟩
 else ⟨0,-30334858250,0,0,16997211535,4278471914,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨756444499345,-273258243289,0,0,0,0,0,0,0,[],[⟨1,2,186,27325824329⟩]⟩
 else (if j < 769 then ⟨770593686250,-252260040882,0,0,0,0,0,0,0,[],[⟨1,2,186,29171415209⟩]⟩
 else ⟨775701164391,-237949997230,0,0,0,0,0,0,0,[],[⟨1,2,186,31685821964⟩]⟩))
 else (if j < 777 then ⟨797315032094,-206162077572,0,0,0,0,0,0,0,[],[⟨1,2,186,32136930024⟩]⟩
 else (if j < 781 then ⟨587764194145,-90793389492,0,0,0,0,0,0,0,[],[⟨1,2,186,25382741067⟩]⟩
 else ⟨0,-59482657948,0,0,0,0,0,0,0,[],[⟨1,2,186,23146260242⟩]⟩))))))))

def p33_q9 : Book := ⟨33,true,false,6311814073346,-7612981964402,827217044807,0,306542368422,38971896721186,12611366092,0,⟨85,24,13,1,0,0,0,0⟩,p33_q9Rates⟩
def p33_q9Root : AcrossRates := ⟨8000000000,4367738745,157238594804,-71905261471,-10206432467,167307104767,6,20⟩

theorem p33_q9_upper : weightedUpper p33_q9 = -43574319694 := by decide +kernel

theorem p33_q9_private : PrivOK p33_q9 := by
  have a : groups.all (fun p => (p33_q9.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_q9Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_q9Test0 : p33_q9Keys0.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_q9Test2 : p33_q9Keys2.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_q9Test4 : p33_q9Keys4.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_q9Test6 : p33_q9Keys6.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_q9Test8 : p33_q9Keys8.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_q9Test10 : p33_q9Keys10.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_q9Test12 : p33_q9Keys12.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_q9Test14 : p33_q9Keys14.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_q9Test16 : p33_q9Keys16.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_q9Test18 : p33_q9Keys18.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_q9Test20 : p33_q9Keys20.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_q9Test22 : p33_q9Keys22.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_q9Test24 : p33_q9Keys24.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_q9Test26 : p33_q9Keys26.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_q9Test28 : p33_q9Keys28.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_q9Test30 : p33_q9Keys30.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_q9Test32 : p33_q9Keys32.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_q9Test34 : p33_q9Keys34.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_q9Test36 : p33_q9Keys36.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_q9Test38 : p33_q9Keys38.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_q9Test40 : p33_q9Keys40.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_q9Test42 : p33_q9Keys42.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_q9Test44 : p33_q9Keys44.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_q9Test46 : p33_q9Keys46.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_q9Test48 : p33_q9Keys48.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_q9Test50 : p33_q9Keys50.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_q9Test52 : p33_q9Keys52.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_q9Test54 : p33_q9Keys54.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_q9Test56 : p33_q9Keys56.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_q9Test58 : p33_q9Keys58.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_q9Test60 : p33_q9Keys60.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_q9Test62 : p33_q9Keys62.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_q9Test64 : p33_q9Keys64.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_q9Test66 : p33_q9Keys66.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_q9Test68 : p33_q9Keys68.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_q9Test70 : p33_q9Keys70.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_q9Test72 : p33_q9Keys72.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_q9Test74 : p33_q9Keys74.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_q9Test76 : p33_q9Keys76.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_q9Test78 : p33_q9Keys78.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_q9Test80 : p33_q9Keys80.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_q9Test82 : p33_q9Keys82.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_q9Test84 : p33_q9Keys84.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_q9Test86 : p33_q9Keys86.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_q9Test88 : p33_q9Keys88.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_q9Test90 : p33_q9Keys90.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_q9Test92 : p33_q9Keys92.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_q9Test94 : p33_q9Keys94.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_q9Test96 : p33_q9Keys96.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_q9Test98 : p33_q9Keys98.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_q9Test100 : p33_q9Keys100.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_q9Test102 : p33_q9Keys102.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_q9Test104 : p33_q9Keys104.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_q9Test106 : p33_q9Keys106.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_q9Test108 : p33_q9Keys108.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_q9Test110 : p33_q9Keys110.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_q9Test112 : p33_q9Keys112.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_q9Test114 : p33_q9Keys114.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_q9Test116 : p33_q9Keys116.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_q9Test118 : p33_q9Keys118.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_q9Test120 : p33_q9Keys120.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_q9Test122 : p33_q9Keys122.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_q9Test124 : p33_q9Keys124.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_q9Test126 : p33_q9Keys126.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_q9Test128 : p33_q9Keys128.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_q9Test130 : p33_q9Keys130.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_q9Test132 : p33_q9Keys132.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_q9Test134 : p33_q9Keys134.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_q9Test136 : p33_q9Keys136.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_q9Test138 : p33_q9Keys138.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_q9Test140 : p33_q9Keys140.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_q9Test142 : p33_q9Keys142.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_q9Test144 : p33_q9Keys144.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_q9Test146 : p33_q9Keys146.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_q9Test148 : p33_q9Keys148.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_q9Test150 : p33_q9Keys150.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_q9Test152 : p33_q9Keys152.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_q9Test154 : p33_q9Keys154.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_q9Test156 : p33_q9Keys156.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_q9Test158 : p33_q9Keys158.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel
private def p33_q9Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_q9Test160 : p33_q9Keys160.all (acrossTest p33_q9 p33_q9Root) = true := by decide +kernel

theorem p33_q9_checked : AcrossChecked p33_q9 p33_q9Root := by
  apply across_of_test
  rw [show groups = p33_q9Keys0 ++ p33_q9Keys2 ++ p33_q9Keys4 ++ p33_q9Keys6 ++ p33_q9Keys8 ++ p33_q9Keys10 ++ p33_q9Keys12 ++ p33_q9Keys14 ++ p33_q9Keys16 ++ p33_q9Keys18 ++ p33_q9Keys20 ++ p33_q9Keys22 ++ p33_q9Keys24 ++ p33_q9Keys26 ++ p33_q9Keys28 ++ p33_q9Keys30 ++ p33_q9Keys32 ++ p33_q9Keys34 ++ p33_q9Keys36 ++ p33_q9Keys38 ++ p33_q9Keys40 ++ p33_q9Keys42 ++ p33_q9Keys44 ++ p33_q9Keys46 ++ p33_q9Keys48 ++ p33_q9Keys50 ++ p33_q9Keys52 ++ p33_q9Keys54 ++ p33_q9Keys56 ++ p33_q9Keys58 ++ p33_q9Keys60 ++ p33_q9Keys62 ++ p33_q9Keys64 ++ p33_q9Keys66 ++ p33_q9Keys68 ++ p33_q9Keys70 ++ p33_q9Keys72 ++ p33_q9Keys74 ++ p33_q9Keys76 ++ p33_q9Keys78 ++ p33_q9Keys80 ++ p33_q9Keys82 ++ p33_q9Keys84 ++ p33_q9Keys86 ++ p33_q9Keys88 ++ p33_q9Keys90 ++ p33_q9Keys92 ++ p33_q9Keys94 ++ p33_q9Keys96 ++ p33_q9Keys98 ++ p33_q9Keys100 ++ p33_q9Keys102 ++ p33_q9Keys104 ++ p33_q9Keys106 ++ p33_q9Keys108 ++ p33_q9Keys110 ++ p33_q9Keys112 ++ p33_q9Keys114 ++ p33_q9Keys116 ++ p33_q9Keys118 ++ p33_q9Keys120 ++ p33_q9Keys122 ++ p33_q9Keys124 ++ p33_q9Keys126 ++ p33_q9Keys128 ++ p33_q9Keys130 ++ p33_q9Keys132 ++ p33_q9Keys134 ++ p33_q9Keys136 ++ p33_q9Keys138 ++ p33_q9Keys140 ++ p33_q9Keys142 ++ p33_q9Keys144 ++ p33_q9Keys146 ++ p33_q9Keys148 ++ p33_q9Keys150 ++ p33_q9Keys152 ++ p33_q9Keys154 ++ p33_q9Keys156 ++ p33_q9Keys158 ++ p33_q9Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_q9Test0, p33_q9Test2, p33_q9Test4, p33_q9Test6, p33_q9Test8, p33_q9Test10, p33_q9Test12, p33_q9Test14, p33_q9Test16, p33_q9Test18, p33_q9Test20, p33_q9Test22, p33_q9Test24, p33_q9Test26, p33_q9Test28, p33_q9Test30, p33_q9Test32, p33_q9Test34, p33_q9Test36, p33_q9Test38, p33_q9Test40, p33_q9Test42, p33_q9Test44, p33_q9Test46, p33_q9Test48, p33_q9Test50, p33_q9Test52, p33_q9Test54, p33_q9Test56, p33_q9Test58, p33_q9Test60, p33_q9Test62, p33_q9Test64, p33_q9Test66, p33_q9Test68, p33_q9Test70, p33_q9Test72, p33_q9Test74, p33_q9Test76, p33_q9Test78, p33_q9Test80, p33_q9Test82, p33_q9Test84, p33_q9Test86, p33_q9Test88, p33_q9Test90, p33_q9Test92, p33_q9Test94, p33_q9Test96, p33_q9Test98, p33_q9Test100, p33_q9Test102, p33_q9Test104, p33_q9Test106, p33_q9Test108, p33_q9Test110, p33_q9Test112, p33_q9Test114, p33_q9Test116, p33_q9Test118, p33_q9Test120, p33_q9Test122, p33_q9Test124, p33_q9Test126, p33_q9Test128, p33_q9Test130, p33_q9Test132, p33_q9Test134, p33_q9Test136, p33_q9Test138, p33_q9Test140, p33_q9Test142, p33_q9Test144, p33_q9Test146, p33_q9Test148, p33_q9Test150, p33_q9Test152, p33_q9Test154, p33_q9Test156, p33_q9Test158, p33_q9Test160]

end Erdos151.Order67.Master
