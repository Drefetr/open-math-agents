import order67_lean.master.Restricted

/-! Full excess ceiling at 35 highs. All private rates vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def full35Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-8700565,3907978,264521,0,7411357,0,0,[(7,584664)],[]⟩
 else ⟨0,0,0,0,1701743,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,4767210,264521,0,5031732,15574422,4312913,[(10,28814)],[]⟩
 else (if j < 57 then ⟨-7671237,0,-3994717,1732837,264521,0,5501190,0,0,[],[]⟩
 else ⟨-201211053,0,0,454297,264521,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-25877477,0,-10063463,4767210,264521,0,5031732,31888698,0,[],[]⟩
 else ⟨0,-138854823,-10024628,3372576,264521,0,6537970,0,0,[(8,504963)],[]⟩)
 else (if j < 62 then ⟨0,-202269138,0,454297,264521,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-112407284,-9534421,4767210,264521,0,5031732,13186124,4312913,[],[]⟩
 else ⟨-9108875,0,-7989433,1732837,264521,0,5031732,0,0,[(4,2339072)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-100605526,0,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨-21055007,0,-20126927,3723859,264521,0,5031732,2398486,0,[],[]⟩)
 else (if j < 117 then ⟨-13281365,-201770200,-10594746,2516426,264521,0,5104362,0,0,[],[]⟩
 else (if j < 118 then ⟨-908595,-201360543,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨-26786072,-188214829,-19597884,4767210,264521,0,5031732,13186124,4312913,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-109206221,-10210825,2552706,264521,0,5218422,0,0,[],[]⟩
 else ⟨0,-101663612,0,454297,264521,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-112407284,-19068841,4767210,264521,0,5062294,11453547,4312913,[],[]⟩
 else (if j < 169 then ⟨-13758929,0,-16334432,2268240,264521,0,7794725,0,0,[(10,121299)],[]⟩
 else ⟨-67070351,0,0,454297,264521,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-20020559,0,-30190390,3311845,264521,0,5031732,0,0,[(6,424281)],[]⟩
 else ⟨-14719003,-224547521,-16301762,2516426,264521,0,5031732,0,0,[(6,77284)],[]⟩)
 else (if j < 174 then ⟨-2346233,-197576673,0,454297,264521,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-28223710,-256834187,-29661347,4767210,264521,0,5031732,13186124,0,[],[]⟩
 else ⟨-25311416,-111609624,-37361633,4370002,264521,0,7386692,0,0,[(10,154228)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-1817190,-100755017,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨-27694667,-121142629,-29132305,4767210,264521,0,5988869,11453547,4312913,[],[]⟩)
 else (if j < 181 then ⟨0,-87058147,-15316238,2552706,300802,0,5031732,0,0,[(3,445412),(7,339277)],[]⟩
 else (if j < 182 then ⟨0,-68128436,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨0,-112407284,-28603262,4767210,264521,0,5031732,9720970,4312913,[],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-33109924,0,-54739889,4740169,291563,0,11048448,0,0,[],[]⟩
 else ⟨-50302763,0,0,454297,264521,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-33109924,0,-40253853,4740169,291563,0,11911748,14486036,0,[],[]⟩
 else (if j < 229 then ⟨-21593229,-225109033,-36268018,3394375,306745,0,5839873,0,0,[],[]⟩
 else ⟨-3783870,-190917527,0,454297,264521,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-32575911,-348337881,-39724811,4767210,264521,0,5031732,13186124,0,[],[]⟩
 else ⟨-31825566,-130691436,-50649315,4767210,264521,0,7790249,0,0,[],[]⟩)
 else (if j < 234 then ⟨-3254828,-98408784,0,454297,264521,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-31825566,-130691436,-39195768,4767210,264521,0,7954088,11453547,0,[],[]⟩
 else ⟨-22348779,-96931196,-35007687,3676405,337108,0,6812960,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-2725785,-67219841,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨-31075220,-121956091,-38666725,4767210,264521,0,6589439,9720970,4312913,[],[]⟩)
 else (if j < 241 then ⟨0,-78003604,-22563261,2803642,264521,0,5674741,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-51360848,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨0,-107098716,-38137683,4512126,264521,0,5031732,4927378,4057828,[],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-40253853,0,-64327602,4710434,321297,0,12155130,0,0,[],[]⟩
 else ⟨-40242211,0,0,454297,264521,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-39611259,-226020598,-62065983,4710434,321297,0,7336947,0,0,[],[]⟩
 else (if j < 288 then ⟨-13847334,-146879804,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨-38644360,-138358917,-59317907,4669896,321297,0,7558843,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-13318291,-81686175,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨-27361558,-97042383,-39991058,3270813,390355,0,5984621,0,0,[],[]⟩)
 else (if j < 294 then ⟨-12789248,-59602271,0,454297,264521,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-38666725,-131504899,-48730189,4767210,264521,0,8706179,9720970,0,[],[]⟩
 else ⟨-24105620,-78846374,-32626724,2840526,375173,0,5568757,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-31075881,-43591878,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨-38137683,-122896972,-48201146,4767210,264521,0,7062836,7988393,0,[],[]⟩)
 else (if j < 301 then ⟨0,-72385181,-32097682,2948024,264521,0,5031732,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-41300296,0,454297,264521,0,0,0,0,[],[]⟩
 else ⟨0,-114777862,-47672103,4767210,264521,0,5982823,6255816,4312913,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-6141746,0,-76094393,5031732,0,264521,16961568,0,0,[],[]⟩
 else ⟨-10172016,0,0,718819,0,264521,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-846187,-119043304,-61386803,4435917,523554,264521,14254813,0,0,[],[]⟩
 else (if j < 344 then ⟨28890600,-206543182,0,718819,0,264521,0,0,0,[],[]⟩
 else ⟨-3055064,-114791153,-65876516,4778157,0,264521,9525083,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨29419643,-90413419,0,718819,0,264521,0,0,0,[],[]⟩
 else ⟨-354371,-96857401,-62513551,4506701,0,264521,6369883,0,0,[(4,676592)],[]⟩)
 else (if j < 352 then ⟨29948685,-51350803,0,718819,0,264521,0,0,0,[],[]⟩
 else (if j < 353 then ⟨7996446,-65272668,-42287823,3528979,881270,264521,9098353,0,0,[],[]⟩
 else ⟨30477728,-31554974,0,718819,0,264521,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨7329495,-60660203,-41758781,3676285,890043,264521,7023621,0,0,[],[]⟩
 else ⟨31006771,-19465859,0,718819,0,264521,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-60068952,-41229738,3900922,1130810,264521,5031732,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-11230102,0,718819,0,264521,0,0,0,[],[]⟩
 else ⟨-4876843,0,-74293807,4309893,0,264521,22651628,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-11032238,0,0,718819,0,264521,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-5985246,-132672802,-72419722,4514573,517158,264521,19142464,0,0,[],[]⟩
 else ⟨24380790,-224568487,0,718819,0,264521,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-7093649,-125011977,-74682904,4719254,0,264521,11687159,0,0,[],[]⟩
 else (if j < 404 then ⟨24909832,-101945498,0,718819,0,264521,0,0,0,[],[]⟩
 else ⟨4097318,-99368060,-52512745,3386513,1539911,264521,10777225,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨25438875,-60718473,0,718819,0,264521,0,0,0,[],[]⟩
 else ⟨4259651,-77997534,-51983702,3432352,1539911,264521,10756479,0,0,[(4,477259)],[]⟩)
 else (if j < 412 then ⟨25967918,-39840439,0,718819,0,264521,0,0,0,[],[]⟩
 else (if j < 413 then ⟨2904317,-69084032,-51454660,3667899,956782,264521,8836209,0,0,[],[]⟩
 else ⟨26496960,-27102002,0,718819,0,264521,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨3039515,-63784572,-50925617,3717130,1112622,264521,7160346,0,0,[(5,353033)],[]⟩
 else ⟨27026003,-18433363,0,718819,0,264521,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-57777416,-50396574,3681044,1134472,264521,5031732,0,0,[(2,1392321)],[]⟩
 else (if j < 452 then ⟨0,-12090323,0,718819,0,264521,0,0,0,[],[]⟩
 else ⟨-8807243,-145388651,-84799767,4593229,438502,0,26756473,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨22188041,-223341466,0,718819,0,0,0,0,0,[],[]⟩
 else ⟨-14147987,-138534224,-85690239,4797910,0,264521,14480662,0,0,[],[]⟩)
 else (if j < 460 then ⟨18484742,-103221926,0,718819,0,264521,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-7841568,-111695282,-70938581,4075738,955994,264521,13223329,0,0,[],[]⟩
 else ⟨19013785,-63887470,0,718819,0,264521,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-1201181,-82724460,-62047166,3311820,1347000,264521,10388120,0,0,[(8,512656)],[]⟩
 else ⟨19542827,-43955720,0,718819,0,264521,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-3077114,-80545691,-61518123,3612442,1281165,264521,8802250,0,0,[(6,327170)],[]⟩
 else (if j < 472 then ⟨20071870,-31785053,0,718819,0,264521,0,0,0,[],[]⟩
 else ⟨262119,-68273762,-61356665,3261168,1770564,264521,6873258,0,0,[(3,1279508)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨20600913,-23494928,0,718819,0,264521,0,0,0,[],[]⟩
 else ⟨415738,-60504093,-60460038,3308096,1684448,264521,6937306,0,0,[],[]⟩)
 else (if j < 480 then ⟨-26678285,-10592506,0,718819,0,264521,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-55683666,-59930995,3334248,1540171,262910,5031732,0,0,[(2,2647527)],[]⟩
 else ⟨0,-12735489,0,718819,0,264521,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-36754686,-73168714,0,0,0,5031732,0,0,[],[]⟩
 else ⟨-38472460,-216034854,0,7564375,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-26472458,-72639672,0,0,0,5031732,0,0,[],[]⟩
 else (if j < 520 then ⟨22571586,-52004219,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-18415280,-72110629,0,0,0,5031732,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨18868287,-35873220,0,0,0,264521,0,0,0,[],[]⟩
 else ⟨0,-15624618,-71581586,0,0,0,5031732,0,0,[],[]⟩)
 else (if j < 528 then ⟨19397330,-25559770,0,0,0,264521,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-12833956,-71052544,0,0,0,5031732,0,0,[],[]⟩
 else ⟨11752962,-14421083,0,0,0,264521,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-10043293,-70523501,0,0,0,5031732,0,0,[],[]⟩
 else ⟨14543624,-11630421,0,0,0,264521,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7252631,-69994458,0,0,0,5031732,0,0,[],[]⟩
 else (if j < 540 then ⟨17334287,-8839759,0,0,0,264521,0,0,0,[],[]⟩
 else ⟨0,-4461969,-69465416,0,0,0,5031732,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-6049097,0,0,0,264521,0,0,0,[],[]⟩
 else ⟨-42837451,-211657384,0,7372993,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-28478743,-82174092,0,0,0,5031732,0,0,[],[]⟩
 else (if j < 580 then ⟨6844512,-53507780,0,1228878,0,0,0,0,0,[],[]⟩
 else ⟨0,-25688081,-81645050,0,0,0,5031732,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨13729901,-28444303,0,434335,0,0,0,0,0,[],[]⟩
 else ⟨0,-22897419,-81116007,0,0,0,5031732,0,0,[],[]⟩)
 else (if j < 588 then ⟨12627945,-27692389,0,638210,1433151,0,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-20106757,-80586964,0,0,0,5031732,0,0,[],[]⟩
 else ⟨5422602,-32982581,0,1075965,2004679,264521,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-17316094,-80057922,0,0,0,5031732,0,0,[],[]⟩
 else ⟨7382046,-28403918,0,897165,2534369,264521,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-14525432,-79528879,0,0,0,5031732,0,0,[],[]⟩
 else (if j < 600 then ⟨6336490,-27581503,0,1093990,2293603,264521,0,0,0,[],[]⟩
 else ⟨0,-11734770,-78999836,0,0,0,5031732,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-18478951,0,833131,2234443,0,0,0,0,[],[]⟩
 else ⟨8206489,-38181094,0,321625,2316441,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨0,-32960882,-91179470,0,0,0,5031732,0,0,[],[]⟩
 else (if j < 644 then ⟨6900334,-37998266,0,551025,2568199,0,0,0,0,[],[]⟩
 else ⟨0,-30170220,-90650428,0,0,0,5031732,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨7652877,-34609825,0,523087,3018510,0,0,0,0,[],[]⟩
 else ⟨0,-27379558,-90121385,0,0,0,5031732,0,0,[],[]⟩)
 else (if j < 652 then ⟨10972256,-28715812,0,174295,3589987,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨0,-24588895,-89592342,0,0,0,5031732,0,0,[],[]⟩
 else ⟨4530189,-33987650,0,1045684,2686423,0,0,0,0,[],[]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-21798233,-89063300,0,0,0,5031732,0,0,[],[]⟩
 else ⟨-10606411,-31081955,0,931158,3297876,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-19007571,-88534257,0,0,0,5031732,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-20424079,0,0,3779291,0,0,0,0,[],[]⟩
 else ⟨5412486,-39704641,0,0,3970464,0,0,0,0,[],[]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨-844406,-46767772,0,848242,3513307,0,0,0,0,[],[]⟩
 else ⟨5299921,-37462776,0,0,4555789,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨1721841,-36341843,0,0,4848452,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-13595562,-35220911,0,0,5141114,0,0,0,0,[],[]⟩
 else ⟨0,-35028021,0,0,5125040,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-5748860,-53510047,0,406731,4367673,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-12281717,-66143466,0,1321323,4303963,0,0,0,0,[],[]⟩
 else ⟨-16281047,-71120656,0,1948472,4059555,0,0,0,0,[],[]⟩))
 else (if j < 777 then ⟨-10963631,-52008555,0,0,6100407,0,0,0,0,[],[]⟩
 else (if j < 781 then ⟨-34803252,-47167371,0,107851,5709400,0,0,0,0,[],[]⟩
 else ⟨0,-47877494,0,0,5817251,66130,0,0,0,[],[]⟩))))))))

def full35Book : Book := ⟨35,false,false,-20583141,-238244039,0,0,0,0,264521,718819,⟨116,16,11,0,0,0,1,0⟩,full35Rates⟩

private def full35Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem full35Test0 : full35Keys0.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem full35Test2 : full35Keys2.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem full35Test4 : full35Keys4.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem full35Test6 : full35Keys6.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem full35Test8 : full35Keys8.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem full35Test10 : full35Keys10.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem full35Test12 : full35Keys12.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem full35Test14 : full35Keys14.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem full35Test16 : full35Keys16.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem full35Test18 : full35Keys18.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem full35Test20 : full35Keys20.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem full35Test22 : full35Keys22.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem full35Test24 : full35Keys24.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem full35Test26 : full35Keys26.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem full35Test28 : full35Keys28.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem full35Test30 : full35Keys30.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem full35Test32 : full35Keys32.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem full35Test34 : full35Keys34.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem full35Test36 : full35Keys36.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem full35Test38 : full35Keys38.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem full35Test40 : full35Keys40.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem full35Test42 : full35Keys42.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem full35Test44 : full35Keys44.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem full35Test46 : full35Keys46.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem full35Test48 : full35Keys48.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem full35Test50 : full35Keys50.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem full35Test52 : full35Keys52.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem full35Test54 : full35Keys54.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem full35Test56 : full35Keys56.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem full35Test58 : full35Keys58.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem full35Test60 : full35Keys60.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem full35Test62 : full35Keys62.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem full35Test64 : full35Keys64.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem full35Test66 : full35Keys66.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem full35Test68 : full35Keys68.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem full35Test70 : full35Keys70.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem full35Test72 : full35Keys72.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem full35Test74 : full35Keys74.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem full35Test76 : full35Keys76.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem full35Test78 : full35Keys78.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem full35Test80 : full35Keys80.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem full35Test82 : full35Keys82.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem full35Test84 : full35Keys84.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem full35Test86 : full35Keys86.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem full35Test88 : full35Keys88.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem full35Test90 : full35Keys90.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem full35Test92 : full35Keys92.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem full35Test94 : full35Keys94.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem full35Test96 : full35Keys96.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem full35Test98 : full35Keys98.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem full35Test100 : full35Keys100.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem full35Test102 : full35Keys102.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem full35Test104 : full35Keys104.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem full35Test106 : full35Keys106.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem full35Test108 : full35Keys108.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem full35Test110 : full35Keys110.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem full35Test112 : full35Keys112.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem full35Test114 : full35Keys114.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem full35Test116 : full35Keys116.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem full35Test118 : full35Keys118.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem full35Test120 : full35Keys120.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem full35Test122 : full35Keys122.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem full35Test124 : full35Keys124.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem full35Test126 : full35Keys126.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem full35Test128 : full35Keys128.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem full35Test130 : full35Keys130.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem full35Test132 : full35Keys132.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem full35Test134 : full35Keys134.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem full35Test136 : full35Keys136.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem full35Test138 : full35Keys138.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem full35Test140 : full35Keys140.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem full35Test142 : full35Keys142.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem full35Test144 : full35Keys144.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem full35Test146 : full35Keys146.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem full35Test148 : full35Keys148.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem full35Test150 : full35Keys150.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem full35Test152 : full35Keys152.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem full35Test154 : full35Keys154.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem full35Test156 : full35Keys156.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem full35Test158 : full35Keys158.all (reducedTest full35Book) = true := by decide +kernel
private def full35Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem full35Test160 : full35Keys160.all (reducedTest full35Book) = true := by decide +kernel

theorem full35Checked : Restricted full35Book := by
  apply restrictedOfTest
  rw [show groups = full35Keys0 ++ full35Keys2 ++ full35Keys4 ++ full35Keys6 ++ full35Keys8 ++ full35Keys10 ++ full35Keys12 ++ full35Keys14 ++ full35Keys16 ++ full35Keys18 ++ full35Keys20 ++ full35Keys22 ++ full35Keys24 ++ full35Keys26 ++ full35Keys28 ++ full35Keys30 ++ full35Keys32 ++ full35Keys34 ++ full35Keys36 ++ full35Keys38 ++ full35Keys40 ++ full35Keys42 ++ full35Keys44 ++ full35Keys46 ++ full35Keys48 ++ full35Keys50 ++ full35Keys52 ++ full35Keys54 ++ full35Keys56 ++ full35Keys58 ++ full35Keys60 ++ full35Keys62 ++ full35Keys64 ++ full35Keys66 ++ full35Keys68 ++ full35Keys70 ++ full35Keys72 ++ full35Keys74 ++ full35Keys76 ++ full35Keys78 ++ full35Keys80 ++ full35Keys82 ++ full35Keys84 ++ full35Keys86 ++ full35Keys88 ++ full35Keys90 ++ full35Keys92 ++ full35Keys94 ++ full35Keys96 ++ full35Keys98 ++ full35Keys100 ++ full35Keys102 ++ full35Keys104 ++ full35Keys106 ++ full35Keys108 ++ full35Keys110 ++ full35Keys112 ++ full35Keys114 ++ full35Keys116 ++ full35Keys118 ++ full35Keys120 ++ full35Keys122 ++ full35Keys124 ++ full35Keys126 ++ full35Keys128 ++ full35Keys130 ++ full35Keys132 ++ full35Keys134 ++ full35Keys136 ++ full35Keys138 ++ full35Keys140 ++ full35Keys142 ++ full35Keys144 ++ full35Keys146 ++ full35Keys148 ++ full35Keys150 ++ full35Keys152 ++ full35Keys154 ++ full35Keys156 ++ full35Keys158 ++ full35Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, full35Test0, full35Test2, full35Test4, full35Test6, full35Test8, full35Test10, full35Test12, full35Test14, full35Test16, full35Test18, full35Test20, full35Test22, full35Test24, full35Test26, full35Test28, full35Test30, full35Test32, full35Test34, full35Test36, full35Test38, full35Test40, full35Test42, full35Test44, full35Test46, full35Test48, full35Test50, full35Test52, full35Test54, full35Test56, full35Test58, full35Test60, full35Test62, full35Test64, full35Test66, full35Test68, full35Test70, full35Test72, full35Test74, full35Test76, full35Test78, full35Test80, full35Test82, full35Test84, full35Test86, full35Test88, full35Test90, full35Test92, full35Test94, full35Test96, full35Test98, full35Test100, full35Test102, full35Test104, full35Test106, full35Test108, full35Test110, full35Test112, full35Test114, full35Test116, full35Test118, full35Test120, full35Test122, full35Test124, full35Test126, full35Test128, full35Test130, full35Test132, full35Test134, full35Test136, full35Test138, full35Test140, full35Test142, full35Test144, full35Test146, full35Test148, full35Test150, full35Test152, full35Test154, full35Test156, full35Test158, full35Test160]

end Erdos151.Order67.Master
