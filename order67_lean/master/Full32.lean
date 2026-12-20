import order67_lean.master.Restricted

/-! Full excess ceiling at 32 highs. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def lastFullRates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,3141600,213819,0,7129396,0,0,[],[]⟩
 else ⟨0,0,0,0,1687594,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,5350994,213819,0,5564813,21041845,4769840,[],[]⟩
 else (if j < 57 then ⟨-13855534,0,-7236884,3273112,213819,0,7835257,0,0,[],[]⟩
 else ⟨-188643233,0,0,581154,213819,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-30450161,0,-11129626,5346256,218557,0,6304260,20966029,4769840,[],[]⟩
 else ⟨0,-143048598,-6844316,3281879,213819,0,6493588,0,0,[(8,412069)],[]⟩)
 else (if j < 62 then ⟨0,-189498509,0,581154,213819,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-115525071,-10701988,5331489,213819,0,5564813,17441087,4750334,[],[]⟩
 else ⟨-13887877,0,-16030105,3078411,213819,0,7853831,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-94321617,0,0,581154,213819,0,0,0,0,[],[]⟩
 else ⟨-32068538,0,-22259251,5350994,213819,0,7453838,21041845,0,[],[]⟩)
 else (if j < 117 then ⟨-13965751,-195842039,-12994039,3141600,213819,0,5564813,0,0,[],[]⟩
 else (if j < 118 then ⟨-1162309,-188336200,0,581154,213819,0,0,0,0,[],[]⟩
 else ⟨-31626685,-192547441,-21831614,5348625,216188,0,5564813,17637242,4769840,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-103739293,-12846959,3211740,213819,0,6251387,0,0,[(7,400797)],[]⟩
 else ⟨0,-95176892,0,581154,213819,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-115778789,-21403976,5294994,213819,0,5564813,13636456,4713840,[],[]⟩
 else (if j < 169 then ⟨-33630054,0,-54203275,5336779,228034,0,9649266,0,0,[],[]⟩
 else ⟨-62881078,0,0,581154,213819,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-21385425,0,-33388877,3809754,213819,0,5564813,2546962,0,[],[]⟩
 else ⟨-15050186,-204210215,-23365398,3078411,213819,0,5564813,0,0,[],[]⟩)
 else (if j < 174 then ⟨-2752255,-183993998,0,581154,213819,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-33230847,-138586526,-32961239,5350994,213819,0,7575713,17675150,0,[],[]⟩
 else ⟨-25904413,-107988692,-36493862,4488644,213819,0,7636526,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-2324618,-94014583,0,581154,213819,0,0,0,0,[],[]⟩
 else ⟨-32803209,-127945109,-32533602,5350994,213819,0,6458874,14308455,4769840,[],[]⟩)
 else (if j < 181 then ⟨0,-86168590,-19270439,3211740,213819,0,6243796,0,0,[(6,315628)],[]⟩
 else (if j < 182 then ⟨0,-63736353,0,581154,213819,0,0,0,0,[],[]⟩
 else ⟨0,-118067387,-32105964,5350994,213819,0,5564813,10941759,4769840,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-40202169,0,-65560348,5350994,213819,0,10279274,0,0,[],[]⟩
 else ⟨-47160808,0,0,581154,213819,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-40202169,0,-44518503,5350994,213819,0,12299577,21041845,0,[],[]⟩
 else (if j < 229 then ⟨-24370685,-198475962,-40059837,3542146,213819,0,5564813,0,0,[],[]⟩
 else ⟨-7027813,-168415069,0,581154,213819,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-38841471,-151455018,-44090865,5350994,213819,0,10047303,17675150,0,[],[]⟩
 else ⟨-30788144,-120750159,-47882198,4512610,221039,0,7302822,0,0,[],[]⟩)
 else (if j < 234 then ⟨-6600175,-88576717,0,581154,213819,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-37437450,-140698076,-43663227,5343774,221039,0,8207034,14192929,0,[],[]⟩
 else ⟨-22417293,-89689983,-31431692,3559879,526888,0,7405636,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-6172538,-61678841,0,581154,213819,0,0,0,0,[],[]⟩
 else ⟨-36746212,-130172185,-43235590,5350994,213819,0,6902483,10941759,4769840,[],[]⟩)
 else (if j < 241 then ⟨0,-76198478,-28860093,3342260,273003,0,6171500,0,0,[(4,675064)],[]⟩
 else (if j < 242 then ⟨0,-48016084,0,581154,213819,0,0,0,0,[],[]⟩
 else ⟨0,-114649384,-42807952,5147603,213819,0,5564813,5134372,4566449,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-46546837,0,-76310894,5327302,237511,0,11101307,0,0,[],[]⟩
 else ⟨-37728647,0,0,581154,213819,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-43472151,-189896682,-67945928,5041637,523176,0,8201198,0,0,[],[]⟩
 else (if j < 288 then ⟨-13631228,-134973598,0,585893,213819,0,0,0,0,[],[]⟩
 else ⟨-31605091,-116270256,-47920532,3689048,523176,0,6646606,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-13194113,-75385723,0,583524,213819,0,0,0,0,[],[]⟩
 else ⟨-22493889,-79862554,-33323371,2563062,680349,0,5564813,0,0,[(5,667540)],[]⟩)
 else (if j < 294 then ⟨-12756998,-55231688,0,581154,213819,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-43444495,-143980754,-54365215,5350994,213819,0,8515977,10941759,0,[],[]⟩
 else ⟨-23909587,-76652245,-33300624,2974641,374500,0,5884846,0,0,[(5,189388)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-25364456,-41674970,0,589851,213819,0,0,0,0,[],[]⟩
 else ⟨-42807952,-133041986,-53937578,5350994,213819,0,7044151,7575064,4769840,[],[]⟩)
 else (if j < 301 then ⟨0,-73888528,-32468095,3246810,213819,0,5564813,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-38583922,0,589851,213819,0,0,0,0,[],[]⟩
 else ⟨0,-116345003,-53509940,5111068,213819,0,5564813,1662974,4529914,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-13971278,0,-87725179,5564813,0,213819,15336479,0,0,[],[]⟩
 else ⟨-8536778,0,0,794973,0,213819,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-12586102,-142058971,-80717222,5445121,119692,213819,11769233,0,0,[],[]⟩
 else (if j < 344 then ⟨24615077,-175151327,0,794973,0,213819,0,0,0,[],[]⟩
 else ⟨2075665,-113277231,-50723644,3665854,1331705,213819,9766072,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨25042715,-76551038,0,794973,0,213819,0,0,0,[],[]⟩
 else ⟨3728059,-77583894,-43597721,3421877,1695238,213819,11193966,0,0,[],[]⟩)
 else (if j < 352 then ⟨25470352,-43399183,0,794973,0,213819,0,0,0,[],[]⟩
 else (if j < 353 then ⟨3149922,-68148319,-43170083,3561594,1695238,157838,8999926,0,0,[(8,132789)],[]⟩
 else ⟨25897990,-26609437,0,794973,0,213819,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨3344242,-60901376,-42742446,3667646,1331705,213819,7344946,0,0,[(4,562343)],[]⟩
 else ⟨26325628,-16364534,0,794973,0,213819,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-58128631,-42314808,3667646,1897166,213819,5564813,0,0,[(2,2242573)],[]⟩
 else (if j < 392 then ⟨0,-9392053,0,794973,0,213819,0,0,0,[],[]⟩
 else ⟨-12981519,0,-93660610,5240176,0,213819,22047663,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-9920679,0,0,794973,0,213819,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-15150979,-158227011,-93761923,5564813,0,213819,15945641,0,0,[],[]⟩
 else ⟨23007738,-208346450,0,794973,0,213819,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨2601034,-91479319,-57504151,3121319,2443494,213819,16829141,0,0,[],[]⟩
 else (if j < 404 then ⟨23435375,-94166088,0,794973,0,213819,0,0,0,[],[]⟩
 else ⟨552268,-99973203,-56856678,3534053,2030760,213819,12640593,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨23863013,-55820876,0,794973,0,213819,0,0,0,[],[]⟩
 else ⟨1877313,-77512140,-54299709,3421877,2030760,213819,11895550,0,0,[(1,867000),(7,331456)],[]⟩)
 else (if j < 412 then ⟨24290651,-36434451,0,794973,0,213819,0,0,0,[],[]⟩
 else (if j < 413 then ⟨1736903,-69447720,-53872071,3667646,1331705,213819,9432833,0,0,[(3,1126766)],[]⟩
 else ⟨24718288,-24631541,0,794973,0,213819,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨537412,-65471188,-54664780,3871037,1331705,213819,8097131,0,0,[(2,1994470)],[]⟩
 else ⟨25145926,-16620388,0,794973,0,213819,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-61412940,-53016796,3667646,1897166,213819,6216357,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-10775954,0,794973,0,213819,0,0,0,[],[]⟩
 else ⟨-22072236,-174076426,-104891549,5564813,0,213819,21379487,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨16086481,-201129474,0,794973,0,213819,0,0,0,[],[]⟩
 else ⟨-5847220,-114203756,-72384352,3590141,1974672,213819,21321538,0,0,[],[]⟩)
 else (if j < 460 then ⟨16514118,-94232047,0,794973,0,213819,0,0,0,[],[]⟩
 else (if j < 461 then ⟨3788595,-85027294,-65856972,2796437,2754160,19047,17253430,0,0,[],[]⟩
 else ⟨16941756,-58314480,0,794973,0,213819,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-4094537,-87778809,-65429335,3477965,1974672,213819,14063112,0,0,[(6,456414)],[]⟩
 else ⟨17369394,-40141878,0,794973,0,213819,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-3218196,-78007861,-65001697,3421877,1974672,213819,10889041,0,0,[(2,3578801)],[]⟩
 else (if j < 472 then ⟨17797032,-29067261,0,794973,0,213819,0,0,0,[],[]⟩
 else ⟨2168877,-64785378,-64574059,2801947,2762866,213819,8757969,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨18224669,-21541637,0,794973,0,213819,0,0,0,[],[]⟩
 else ⟨865117,-59916507,-64146422,3018372,2546441,213819,8822548,0,0,[(2,3976577)],[]⟩)
 else (if j < 480 then ⟨-12754917,-11557263,0,794973,0,213819,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-51560012,-63718784,2572877,2991936,213819,6648946,0,0,[(2,4653749)],[]⟩
 else ⟨0,-11813880,0,794973,0,213819,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-46851375,-77414236,0,0,0,5564813,0,0,[],[]⟩
 else ⟨-18730579,-154833901,0,4763041,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-34931379,-76986598,0,0,0,5564813,0,0,[],[]⟩
 else (if j < 520 then ⟨16143549,-44590814,0,0,0,213819,0,0,0,[],[]⟩
 else ⟨0,-23374115,-76558960,0,0,0,5564813,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨16689555,-30303549,0,0,0,213819,0,0,0,[],[]⟩
 else ⟨0,-19152145,-76131323,0,0,0,5564813,0,0,[],[]⟩)
 else (if j < 528 then ⟨17235561,-21512789,0,0,0,213819,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-14930174,-75703685,0,0,0,5564813,0,0,[],[]⟩
 else ⟨11247261,-24233009,0,801992,0,213819,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-10708204,-75276047,0,0,0,5564813,0,0,[],[]⟩
 else ⟨3243048,-30550852,0,1855974,0,213819,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6486233,-74848410,0,0,0,5564813,0,0,[],[]⟩
 else (if j < 540 then ⟨8729796,-20004993,0,1223585,0,213819,0,0,0,[],[]⟩
 else ⟨0,-5038070,-74420772,0,0,0,5564813,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-4671422,0,0,0,213819,0,0,0,[],[]⟩
 else ⟨-10765481,-111457752,0,2955701,2593040,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-34503741,-87688586,0,0,0,5564813,0,0,[],[]⟩
 else (if j < 580 then ⟨13307768,-33220828,0,0,2558034,0,0,0,0,[],[]⟩
 else ⟨0,-30281770,-87260948,0,0,0,5564813,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨8972269,-34838951,0,573545,2362637,0,0,0,0,[],[]⟩
 else ⟨0,-26059800,-86833311,0,0,0,5564813,0,0,[],[]⟩)
 else (if j < 588 then ⟨3061971,-37734734,0,1081470,2130453,153082,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-21837829,-86405673,0,0,0,5564813,0,0,[],[]⟩
 else ⟨1161210,-36220043,0,1251046,2069716,213819,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-17615859,-85978035,0,0,0,5564813,0,0,[],[]⟩
 else ⟨6251575,-26008462,0,668205,2303477,213819,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-13393888,-85550398,0,0,0,5564813,0,0,[],[]⟩
 else (if j < 600 then ⟨-2323617,-18667091,0,0,3647953,197742,0,0,0,[],[]⟩
 else ⟨0,-9171918,-85122760,0,0,0,5564813,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-12870442,0,0,2166540,213819,0,0,0,[],[]⟩
 else ⟨6050546,-41510625,0,95450,3300135,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨0,-37189426,-97962936,0,0,0,5564813,0,0,[],[]⟩
 else (if j < 644 then ⟨2737644,-44678319,0,563018,3334853,0,0,0,0,[],[]⟩
 else ⟨0,-32967455,-97535299,0,0,0,5564813,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨2499020,-40315920,0,646301,3314946,0,0,0,0,[],[]⟩
 else ⟨0,-28745484,-97107661,0,0,0,5564813,0,0,[],[]⟩)
 else (if j < 652 then ⟨209093,-42496184,0,985996,3394048,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨0,-24523514,-96680023,0,0,0,5564813,0,0,[],[]⟩
 else ⟨-3580536,-26771434,0,0,4068893,0,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-20301543,-96252386,0,0,0,5564813,0,0,[],[]⟩
 else ⟨-36155373,-24088943,0,0,4273172,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-16079573,-95824748,0,0,0,5564813,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-38299147,0,0,5746179,213819,0,0,0,[],[]⟩
 else ⟨-3478232,-48952443,0,528300,3732984,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨-3478310,-51113510,0,375912,4717076,0,0,0,0,[],[]⟩
 else ⟨-2622957,-48164541,0,0,5503097,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨-24714844,-38337072,0,98225,4933942,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-77251745,-35549704,0,0,5304539,0,0,0,0,[],[]⟩
 else ⟨0,-55749013,0,0,7298667,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-17329227,-79976352,0,1115386,5318860,1848,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-24167888,-92673217,0,1992025,5470954,0,0,0,0,[],[]⟩
 else ⟨-28756307,-100164586,0,2697549,5469384,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨-37965142,-53555157,0,344089,5536451,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨-85901411,-56474377,0,485815,5719362,213819,0,0,0,[],[]⟩
 else ⟨0,-70424982,0,0,7924707,0,0,0,0,[],[]⟩))))))))

def lastFullBook : Book := ⟨32,false,false,-12108162,-216012046,0,0,0,0,213819,794973,⟨120,16,10,0,0,2,0,0⟩,lastFullRates⟩

private def lastFullKeys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem lastFullTest0 : lastFullKeys0.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem lastFullTest2 : lastFullKeys2.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem lastFullTest4 : lastFullKeys4.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem lastFullTest6 : lastFullKeys6.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem lastFullTest8 : lastFullKeys8.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem lastFullTest10 : lastFullKeys10.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem lastFullTest12 : lastFullKeys12.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem lastFullTest14 : lastFullKeys14.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem lastFullTest16 : lastFullKeys16.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem lastFullTest18 : lastFullKeys18.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem lastFullTest20 : lastFullKeys20.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem lastFullTest22 : lastFullKeys22.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem lastFullTest24 : lastFullKeys24.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem lastFullTest26 : lastFullKeys26.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem lastFullTest28 : lastFullKeys28.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem lastFullTest30 : lastFullKeys30.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem lastFullTest32 : lastFullKeys32.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem lastFullTest34 : lastFullKeys34.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem lastFullTest36 : lastFullKeys36.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem lastFullTest38 : lastFullKeys38.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem lastFullTest40 : lastFullKeys40.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem lastFullTest42 : lastFullKeys42.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem lastFullTest44 : lastFullKeys44.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem lastFullTest46 : lastFullKeys46.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem lastFullTest48 : lastFullKeys48.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem lastFullTest50 : lastFullKeys50.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem lastFullTest52 : lastFullKeys52.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem lastFullTest54 : lastFullKeys54.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem lastFullTest56 : lastFullKeys56.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem lastFullTest58 : lastFullKeys58.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem lastFullTest60 : lastFullKeys60.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem lastFullTest62 : lastFullKeys62.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem lastFullTest64 : lastFullKeys64.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem lastFullTest66 : lastFullKeys66.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem lastFullTest68 : lastFullKeys68.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem lastFullTest70 : lastFullKeys70.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem lastFullTest72 : lastFullKeys72.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem lastFullTest74 : lastFullKeys74.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem lastFullTest76 : lastFullKeys76.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem lastFullTest78 : lastFullKeys78.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem lastFullTest80 : lastFullKeys80.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem lastFullTest82 : lastFullKeys82.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem lastFullTest84 : lastFullKeys84.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem lastFullTest86 : lastFullKeys86.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem lastFullTest88 : lastFullKeys88.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem lastFullTest90 : lastFullKeys90.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem lastFullTest92 : lastFullKeys92.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem lastFullTest94 : lastFullKeys94.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem lastFullTest96 : lastFullKeys96.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem lastFullTest98 : lastFullKeys98.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem lastFullTest100 : lastFullKeys100.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem lastFullTest102 : lastFullKeys102.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem lastFullTest104 : lastFullKeys104.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem lastFullTest106 : lastFullKeys106.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem lastFullTest108 : lastFullKeys108.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem lastFullTest110 : lastFullKeys110.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem lastFullTest112 : lastFullKeys112.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem lastFullTest114 : lastFullKeys114.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem lastFullTest116 : lastFullKeys116.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem lastFullTest118 : lastFullKeys118.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem lastFullTest120 : lastFullKeys120.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem lastFullTest122 : lastFullKeys122.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem lastFullTest124 : lastFullKeys124.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem lastFullTest126 : lastFullKeys126.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem lastFullTest128 : lastFullKeys128.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem lastFullTest130 : lastFullKeys130.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem lastFullTest132 : lastFullKeys132.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem lastFullTest134 : lastFullKeys134.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem lastFullTest136 : lastFullKeys136.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem lastFullTest138 : lastFullKeys138.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem lastFullTest140 : lastFullKeys140.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem lastFullTest142 : lastFullKeys142.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem lastFullTest144 : lastFullKeys144.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem lastFullTest146 : lastFullKeys146.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem lastFullTest148 : lastFullKeys148.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem lastFullTest150 : lastFullKeys150.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem lastFullTest152 : lastFullKeys152.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem lastFullTest154 : lastFullKeys154.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem lastFullTest156 : lastFullKeys156.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem lastFullTest158 : lastFullKeys158.all (reducedTest lastFullBook) = true := by decide +kernel
private def lastFullKeys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem lastFullTest160 : lastFullKeys160.all (reducedTest lastFullBook) = true := by decide +kernel

theorem lastFullChecked : Restricted lastFullBook := by
  apply restrictedOfTest
  rw [show groups = lastFullKeys0 ++ lastFullKeys2 ++ lastFullKeys4 ++ lastFullKeys6 ++ lastFullKeys8 ++ lastFullKeys10 ++ lastFullKeys12 ++ lastFullKeys14 ++ lastFullKeys16 ++ lastFullKeys18 ++ lastFullKeys20 ++ lastFullKeys22 ++ lastFullKeys24 ++ lastFullKeys26 ++ lastFullKeys28 ++ lastFullKeys30 ++ lastFullKeys32 ++ lastFullKeys34 ++ lastFullKeys36 ++ lastFullKeys38 ++ lastFullKeys40 ++ lastFullKeys42 ++ lastFullKeys44 ++ lastFullKeys46 ++ lastFullKeys48 ++ lastFullKeys50 ++ lastFullKeys52 ++ lastFullKeys54 ++ lastFullKeys56 ++ lastFullKeys58 ++ lastFullKeys60 ++ lastFullKeys62 ++ lastFullKeys64 ++ lastFullKeys66 ++ lastFullKeys68 ++ lastFullKeys70 ++ lastFullKeys72 ++ lastFullKeys74 ++ lastFullKeys76 ++ lastFullKeys78 ++ lastFullKeys80 ++ lastFullKeys82 ++ lastFullKeys84 ++ lastFullKeys86 ++ lastFullKeys88 ++ lastFullKeys90 ++ lastFullKeys92 ++ lastFullKeys94 ++ lastFullKeys96 ++ lastFullKeys98 ++ lastFullKeys100 ++ lastFullKeys102 ++ lastFullKeys104 ++ lastFullKeys106 ++ lastFullKeys108 ++ lastFullKeys110 ++ lastFullKeys112 ++ lastFullKeys114 ++ lastFullKeys116 ++ lastFullKeys118 ++ lastFullKeys120 ++ lastFullKeys122 ++ lastFullKeys124 ++ lastFullKeys126 ++ lastFullKeys128 ++ lastFullKeys130 ++ lastFullKeys132 ++ lastFullKeys134 ++ lastFullKeys136 ++ lastFullKeys138 ++ lastFullKeys140 ++ lastFullKeys142 ++ lastFullKeys144 ++ lastFullKeys146 ++ lastFullKeys148 ++ lastFullKeys150 ++ lastFullKeys152 ++ lastFullKeys154 ++ lastFullKeys156 ++ lastFullKeys158 ++ lastFullKeys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, lastFullTest0, lastFullTest2, lastFullTest4, lastFullTest6, lastFullTest8, lastFullTest10, lastFullTest12, lastFullTest14, lastFullTest16, lastFullTest18, lastFullTest20, lastFullTest22, lastFullTest24, lastFullTest26, lastFullTest28, lastFullTest30, lastFullTest32, lastFullTest34, lastFullTest36, lastFullTest38, lastFullTest40, lastFullTest42, lastFullTest44, lastFullTest46, lastFullTest48, lastFullTest50, lastFullTest52, lastFullTest54, lastFullTest56, lastFullTest58, lastFullTest60, lastFullTest62, lastFullTest64, lastFullTest66, lastFullTest68, lastFullTest70, lastFullTest72, lastFullTest74, lastFullTest76, lastFullTest78, lastFullTest80, lastFullTest82, lastFullTest84, lastFullTest86, lastFullTest88, lastFullTest90, lastFullTest92, lastFullTest94, lastFullTest96, lastFullTest98, lastFullTest100, lastFullTest102, lastFullTest104, lastFullTest106, lastFullTest108, lastFullTest110, lastFullTest112, lastFullTest114, lastFullTest116, lastFullTest118, lastFullTest120, lastFullTest122, lastFullTest124, lastFullTest126, lastFullTest128, lastFullTest130, lastFullTest132, lastFullTest134, lastFullTest136, lastFullTest138, lastFullTest140, lastFullTest142, lastFullTest144, lastFullTest146, lastFullTest148, lastFullTest150, lastFullTest152, lastFullTest154, lastFullTest156, lastFullTest158, lastFullTest160]

end Erdos151.Order67.Master
