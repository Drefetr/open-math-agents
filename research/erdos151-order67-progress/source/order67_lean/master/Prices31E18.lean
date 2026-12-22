import order67_lean.master.AcrossCheck

/-! Integer prices for H = 31, with 18 ≤ E ≤ 24. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p31_e18Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,3227755722,0,3267078174,0,0,[(10,2870177741)],[]⟩
 else ⟨0,0,0,0,15510458934,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-314579617,39322452,3227755722,0,3267078174,0,235934713,[(10,3930091640)],[]⟩
 else (if j < 57 then ⟨0,0,-6455511444,0,3227755722,0,3267078174,0,0,[(9,3746003060)],[]⟩
 else ⟨-1325400889077,0,0,0,3227755722,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-6534156348,0,3227755722,0,3447389006,0,0,[(9,3763479705)],[]⟩
 else ⟨0,-220688148531,0,0,3227755722,0,3267078174,0,0,[(11,2870177741)],[]⟩)
 else (if j < 62 then ⟨0,-1402566221178,0,0,3227755722,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-221474597574,-314579617,39322452,3227755722,0,3298259582,0,235934713,[(9,3840157575)],[]⟩
 else ⟨-6534156348,0,-12989667792,0,3227755722,0,3267078174,0,0,[(8,3515892334)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-563873289931,0,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨-6534156348,0,-13068312696,0,3227755722,0,3975081660,0,0,[(8,3535553561)],[]⟩)
 else (if j < 117 then ⟨0,-231228894910,-6455511444,0,3227755722,0,3267078174,0,0,[(8,3621816164)],[]⟩
 else (if j < 118 then ⟨0,-1212911911964,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨-157289809,-231661441884,-6652123704,19661226,3227755722,0,3409933412,0,0,[(8,3626731471)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-218526329998,0,0,3227755722,0,7837988794,0,0,[],[]⟩
 else ⟨0,-649038622033,0,0,3227755722,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-219312779041,-314579617,39322452,3227755722,0,3314738441,0,235934713,[(8,3727739994)],[]⟩
 else (if j < 169 then ⟨-13068312696,0,-19523824140,0,3227755722,0,3267078174,0,0,[(7,3220035688)],[]⟩
 else ⟨-310030756883,0,0,0,3227755722,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-13068312696,0,-19602469044,0,3227755722,0,4519204954,0,0,[(7,3242505661)],[]⟩
 else ⟨-6534156348,-244436979340,-12989667792,0,3227755722,0,3267078174,0,0,[(7,3341091493)],[]⟩)
 else (if j < 174 then ⟨-389410311705,-244436979340,0,0,3227755722,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-6534156348,-244436979340,-13068312696,0,3227755722,0,3748131474,0,0,[(7,3363561466)],[]⟩
 else ⟨0,-230240198490,-6455511444,0,3227755722,0,7412499795,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-558211467426,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨-286558390,-231099873661,-6813709431,35819799,3227755722,0,3267078174,0,214918793,[(7,3463148057)],[]⟩)
 else (if j < 181 then ⟨0,-216443156370,0,0,3227755722,0,7560356035,0,0,[(7,3594438091)],[]⟩
 else (if j < 182 then ⟨0,-403196088984,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨0,-216521801274,0,0,3267078174,0,3267078174,0,0,[(7,3628143049)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-19602469044,0,-26057980488,0,3227755722,0,3267078174,0,0,[(5,3390672191)],[]⟩
 else ⟨-183109490358,0,0,0,3227755722,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-19602469044,0,-26136625392,0,3227755722,0,3267078174,104397111921,0,[(6,20251293781)],[]⟩
 else (if j < 229 then ⟨-13068312696,-255777918572,-19523824140,0,3227755722,0,3267078174,0,0,[(6,2290492597),(7,579685145)],[]⟩
 else ⟨-193105641011,-254286370504,0,0,3227755722,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-13068312696,-255777918572,-19602469044,0,3227755722,0,4569939998,0,0,[(6,2993006900)],[]⟩
 else ⟨-6534156348,-244436979340,-12989667792,0,3227755722,0,6086563226,0,0,[(6,3108023705)],[]⟩)
 else (if j < 234 then ⟨-6534156348,-460850156471,0,0,3227755722,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-6534156348,-244436979340,-13068312696,0,3227755722,0,3718630318,0,0,[(6,3134238673)],[]⟩
 else ⟨0,-230240198490,-6455511444,0,3227755722,0,6242963555,0,0,[(6,3249255478)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-345311319246,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨-157289809,-230712067916,-6652123704,19661226,3227755722,0,3306444314,0,117967356,[(6,3255809220)],[]⟩)
 else (if j < 241 then ⟨0,-216422624061,0,0,3227755722,0,6684159954,0,0,[(6,3194015931)],[]⟩
 else (if j < 242 then ⟨0,-284274822460,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨0,-216606128838,-104859872,13107484,3227755722,0,3379140469,0,78644904,[(6,3198385092)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-26136625392,0,-32592136836,0,3227755722,0,4297823378,0,0,[(5,2273294419)],[]⟩
 else ⟨-106956730444,0,0,0,3227755722,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-19602469044,-268091752854,-26057980488,0,3247416948,0,3670271234,0,0,[(4,42415771),(5,2424568910)],[]⟩
 else (if j < 288 then ⟨-19602469044,-565539108145,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨-13068312696,-254600950121,-19602469044,0,3267078174,0,3267078174,0,0,[(4,1053700624),(5,1816477118)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-13068312696,-356954689167,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨-6534156348,-244672914052,-13068312696,0,3267078174,0,3267078174,0,0,[(4,206309986),(5,2663867756)],[]⟩)
 else (if j < 294 then ⟨-6534156348,-283070445276,0,0,3227755722,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-6534156348,-244436979340,-13068312696,0,3227755722,0,3448486861,12821756725,0,[(10,2688769054)],[]⟩
 else ⟨0,-230240198490,-6455511444,0,3227755722,0,3267078174,0,0,[(4,3087000245),(5,204661837)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-50484186665,-230240198490,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨0,-230554778108,-6534156348,0,3267078174,0,3267078174,15487757057,0,[(10,2870177741)],[]⟩)
 else (if j < 301 then ⟨0,-216480736656,0,0,3227755722,0,3267078174,0,0,[(2,2326152725),(4,1336297792)],[]⟩
 else (if j < 302 then ⟨0,-216122062546,0,0,3227755722,0,0,0,0,[],[]⟩
 else ⟨0,-216703563885,-131074840,13107484,3234309464,0,3464843394,16726628597,78644904,[(10,2672412522)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨92346129770,0,-86085740041,5026619765,1110636151,3227755722,6137255915,0,0,[],[]⟩
 else ⟨-23014193575,0,0,117830068,0,3227755722,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨102348203470,-160206867082,-75197025776,4583299483,1346850234,3227755722,5118035055,0,0,[(3,1019220861)],[]⟩
 else (if j < 344 then ⟨117399965431,-815779370279,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else ⟨108698855042,-151464778612,-68872589173,4596406967,1540848949,3227755722,7463524532,0,0,[(3,1373584209)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨123855476874,-407050131003,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else ⟨115259226358,-141369965983,-62286002888,4583299483,1540848949,3227755722,5398007951,0,0,[(3,1504235895)],[]⟩)
 else (if j < 352 then ⟨130310988318,-260222663002,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else (if j < 353 then ⟨133270916077,-103266732996,-43560778060,3040403603,2952580035,3227755722,5642668011,0,0,[(4,4957496521)],[]⟩
 else ⟨136766499762,-181044761616,0,117830068,0,3227755722,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨140789195956,-86772753477,-35432469059,2774711494,3285811110,3227755722,4957759774,0,0,[(3,1349394473)],[]⟩
 else ⟨143222011206,-130955816207,0,117830068,0,3227755722,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-68886071219,-26468538414,2369749111,3690773493,3227755722,3267078174,0,0,[(2,4942628039),(3,716117515)],[]⟩
 else (if j < 392 then ⟨0,-95411348786,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else ⟨128290946560,0,-131176333814,6137255915,0,21597914,7734087889,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨22168756943,0,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else (if j < 397 then ⟨108169538084,-163073854577,-78104977529,4136577650,2000678265,2683813760,10215255299,0,0,[(5,76950487)],[]⟩
 else ⟨182783897430,-656460592029,0,117830068,0,29790092,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨105308111641,-154790968647,-72263332574,4213310961,1923944954,3227755722,7563678466,0,0,[(3,710904098)],[]⟩
 else (if j < 404 then ⟨117399965431,-314603645951,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else ⟨114109664766,-138021358115,-63461779448,3920055751,2217200164,3227755722,6072947907,0,0,[(3,1801596506)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨123855476874,-211842727876,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else ⟨125871126062,-117551862370,-51700318152,3256812020,2880443896,3227755722,5506635338,0,0,[(3,4125583985)],[]⟩)
 else (if j < 412 then ⟨130310988318,-152523977657,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else (if j < 413 then ⟨133584859335,-100765861628,-43396796417,2961917788,3175338127,3227755722,4812806532,0,0,[(2,852370868),(3,4378742844)],[]⟩
 else ⟨136766499762,-112321393617,0,117830068,0,3227755722,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨140321905320,-86378433468,-36440338257,2891534153,3245721762,3227755722,3647679651,0,0,[(2,5339175729)],[]⟩
 else ⟨143222011206,-83367833776,0,117830068,0,3227755722,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-72364491851,-28995402786,2739737633,3397518283,3227755722,3302735645,0,0,[(2,7458029322)],[]⟩
 else (if j < 452 then ⟨0,-60842287763,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else ⟨154847829798,-149435178499,-80425572833,2817645511,3319610405,19959479,11329284401,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨176446353342,-521266732203,0,117830068,0,19959479,0,0,0,[],[]⟩
 else ⟨151064955713,-120152221979,-66047585091,2348176292,3789079623,895412401,7887482104,0,0,[(2,872888519)],[]⟩)
 else (if j < 460 then ⟨182652822589,-238944256826,0,117830068,0,36343834,0,0,0,[],[]⟩
 else (if j < 461 then ⟨146884149379,-111432265536,-59513428743,2348176292,3789079623,1561001480,4732685384,0,0,[(2,2726068126)],[]⟩
 else ⟨165152619891,-150225479260,0,117830068,0,1238061786,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨145751725011,-104472336780,-53372496917,2446482422,3690773493,1986913621,3363557728,0,0,[(2,3706669335)],[]⟩
 else ⟨123855476874,-118239026313,0,117830068,0,3227755722,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨145319036395,-96387938816,-46838340569,2446482422,3690773493,2417426125,3267078174,0,0,[(2,4620226573)],[]⟩
 else (if j < 472 then ⟨130310988318,-93582919452,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else ⟨138715933243,-92053895281,-40304184221,2446482422,3690773493,3074289100,3267078174,0,0,[(2,5547318245)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨136766499762,-73172481618,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else ⟨147967216447,-77600878637,-33770027873,2446482422,3690773493,2934500512,3927975448,0,0,[(2,3708085950)],[]⟩)
 else (if j < 480 then ⟨143222011206,-55090703468,0,117830068,0,3227755722,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-75270938489,-30982711820,3070955805,3066300110,3227755722,4810616060,0,0,[(2,1651991579)],[]⟩
 else ⟨0,-39915491995,0,117830068,0,3227755722,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-91711369345,-71893053233,0,0,0,6137255915,0,0,[],[]⟩
 else ⟨59174707870,-436454544281,0,14776785752,0,18321043,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-77874310915,-65437541789,0,0,0,6137255915,0,0,[],[]⟩
 else (if j < 520 then ⟨145868658936,-177723530144,0,4746980799,0,19140261,0,0,0,[],[]⟩
 else ⟨0,-64037252485,-58982030345,0,0,0,6137255915,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨167980541514,-77257083262,0,0,0,1120231718,0,0,0,[],[]⟩
 else ⟨0,-50295548082,-52526518901,0,0,0,6137255915,0,0,[],[]⟩)
 else (if j < 528 then ⟨123855476874,-71580308673,0,201358029,0,3227755722,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-37515174566,-46071007458,0,0,0,6137255915,0,0,[],[]⟩
 else ⟨128987978969,-55729669957,0,0,0,3227755722,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-26658765729,-39615496014,0,0,0,6137255915,0,0,[],[]⟩
 else ⟨130461587484,-41892611527,0,0,0,3227755722,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-16548326938,-33159984570,0,0,0,6137255915,0,0,[],[]⟩
 else (if j < 540 then ⟨107208296169,-28055553097,0,0,0,3227755722,0,0,0,[],[]⟩
 else ⟨0,-6864052885,-26704473126,0,0,0,6137255915,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-22460794611,0,0,0,3227755722,0,0,0,[],[]⟩
 else ⟨52256532735,-458309028476,0,15641557643,5537053199,16682608,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-76158297694,-65516186693,0,0,0,6137255915,0,0,[],[]⟩
 else (if j < 580 then ⟨170981855439,-102383940634,0,1607831236,4666990199,17501825,0,0,0,[],[]⟩
 else ⟨0,-62570059913,-59060675250,0,0,0,6137255915,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨189737493267,-54515788175,0,70315438,4767678723,18321043,0,0,0,[],[]⟩
 else ⟨0,-49725246991,-52605163806,0,0,0,6137255915,0,0,[],[]⟩)
 else (if j < 588 then ⟨175618475848,-44028245970,0,0,4205907525,1065042819,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-37137135326,-46149652362,0,0,0,6137255915,0,0,[],[]⟩
 else ⟨171427123857,-36484755782,0,0,4095181766,1514583408,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-24549023662,-39694140918,0,0,0,6137255915,0,0,[],[]⟩
 else ⟨168013039398,-28404961628,0,0,3765339809,1925816570,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-12698061829,-33238629475,0,0,0,6137255915,0,0,[],[]⟩
 else (if j < 600 then ⟨159779189039,-23136697584,0,0,2984962449,2537873312,0,0,0,[],[]⟩
 else ⟨0,-1841652992,-26783118031,0,0,0,6137255915,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-18957992890,0,0,1614381305,3227755722,0,0,0,[],[]⟩
 else ⟨184570143572,-85196393744,0,861436796,0,0,0,0,0,[],[⟨2,1,286,2539044204⟩]⟩)
 else (if j < 641 then ⟨0,-61999758821,-59139320154,0,0,0,6137255915,0,0,[],[]⟩
 else (if j < 644 then ⟨195738020165,-54543840940,0,0,0,0,0,0,0,[],[⟨2,1,286,2727192047⟩]⟩
 else ⟨0,-49411647157,-52683808710,0,0,0,6137255915,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨200009443021,-39225791918,0,0,0,198359311,0,0,0,[],[⟨2,1,286,2352432339⟩]⟩
 else ⟨0,-36823535492,-46228297266,0,0,0,6137255915,0,0,[],[]⟩)
 else (if j < 652 then ⟨187568775338,-29419343938,0,0,0,1080909266,0,0,0,[],[⟨2,1,286,1911157362⟩]⟩
 else (if j < 653 then ⟨0,-24235423828,-39772785823,0,0,0,6137255915,0,0,[],[]⟩
 else ⟨186976109039,-19409006600,0,0,0,1313748818,0,0,0,[],[⟨3,1,432,44195550⟩,⟨2,1,286,1718249792⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-11647312163,-33317274379,0,0,0,6137255915,0,0,[],[]⟩
 else ⟨170432863987,-6718193119,0,0,669516058,1023109761,0,0,0,[],[⟨2,1,286,1666470741⟩]⟩)
 else (if j < 661 then ⟨0,0,-26861762935,0,0,0,6137255915,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-7471232197,0,0,3876056887,1552147532,0,0,0,[],[]⟩
 else ⟨198923392701,-49032239897,0,0,591536024,0,0,0,0,[],[⟨1,1,162,4311687965⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨205430363802,-39293755037,0,0,320600469,0,0,0,0,[],[⟨1,1,162,4589419833⟩]⟩
 else ⟨211015290595,-30316457116,0,40777872,822583846,15403188,0,0,0,[],[⟨1,1,162,4065236955⟩]⟩)
 else (if j < 717 then ⟨199963636270,-19612895959,0,0,756541336,832607907,0,0,0,[],[⟨1,1,162,3314074746⟩]⟩
 else (if j < 721 then ⟨164589964658,-10849212252,0,0,4936876301,487729825,0,0,0,[],[]⟩
 else ⟨0,-16862813989,0,0,6827450002,155716251,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨192395066709,-60115430034,0,0,0,0,0,0,0,[],[⟨1,2,186,6011543003⟩]⟩
 else (if j < 769 then ⟨190979632761,-63176522600,0,79037298,0,0,0,0,0,[],[⟨1,2,186,7124415003⟩]⟩
 else ⟨192958685107,-59161719729,0,0,0,0,0,0,0,[],[⟨1,2,186,7767924994⟩]⟩))
 else (if j < 777 then ⟨185718444566,-48774050732,0,0,0,0,0,0,0,[],[⟨1,2,186,7819339467⟩]⟩
 else (if j < 781 then ⟨198583086863,-49835992066,0,0,0,0,0,0,0,[],[⟨1,2,186,8688583249⟩]⟩
 else ⟨0,-44298180661,0,0,0,0,0,0,0,[],[⟨1,2,186,9007847636⟩]⟩))))))))

def p31_e18 : Book := ⟨31,true,false,1566049672453,-1923296907804,195667572348,78644904,1466666667,9150142954080,3227755722,117830068,⟨91,20,9,1,0,1,0,0⟩,p31_e18Rates⟩
def p31_e18Root : AcrossRates := ⟨2000000000,1811736781,56254309214,-33717897550,-61289241582,124560818960,9,24⟩

theorem p31_e18_upper : weightedUpper p31_e18 = -82194089948 := by decide +kernel

theorem p31_e18_private : PrivOK p31_e18 := by
  have a : groups.all (fun p => (p31_e18.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p31_e18Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p31_e18Test0 : p31_e18Keys0.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p31_e18Test2 : p31_e18Keys2.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p31_e18Test4 : p31_e18Keys4.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p31_e18Test6 : p31_e18Keys6.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p31_e18Test8 : p31_e18Keys8.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p31_e18Test10 : p31_e18Keys10.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p31_e18Test12 : p31_e18Keys12.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p31_e18Test14 : p31_e18Keys14.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p31_e18Test16 : p31_e18Keys16.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p31_e18Test18 : p31_e18Keys18.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p31_e18Test20 : p31_e18Keys20.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p31_e18Test22 : p31_e18Keys22.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p31_e18Test24 : p31_e18Keys24.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p31_e18Test26 : p31_e18Keys26.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p31_e18Test28 : p31_e18Keys28.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p31_e18Test30 : p31_e18Keys30.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p31_e18Test32 : p31_e18Keys32.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p31_e18Test34 : p31_e18Keys34.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p31_e18Test36 : p31_e18Keys36.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p31_e18Test38 : p31_e18Keys38.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p31_e18Test40 : p31_e18Keys40.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p31_e18Test42 : p31_e18Keys42.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p31_e18Test44 : p31_e18Keys44.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p31_e18Test46 : p31_e18Keys46.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p31_e18Test48 : p31_e18Keys48.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p31_e18Test50 : p31_e18Keys50.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p31_e18Test52 : p31_e18Keys52.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p31_e18Test54 : p31_e18Keys54.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p31_e18Test56 : p31_e18Keys56.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p31_e18Test58 : p31_e18Keys58.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p31_e18Test60 : p31_e18Keys60.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p31_e18Test62 : p31_e18Keys62.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p31_e18Test64 : p31_e18Keys64.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p31_e18Test66 : p31_e18Keys66.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p31_e18Test68 : p31_e18Keys68.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p31_e18Test70 : p31_e18Keys70.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p31_e18Test72 : p31_e18Keys72.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p31_e18Test74 : p31_e18Keys74.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p31_e18Test76 : p31_e18Keys76.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p31_e18Test78 : p31_e18Keys78.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p31_e18Test80 : p31_e18Keys80.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p31_e18Test82 : p31_e18Keys82.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p31_e18Test84 : p31_e18Keys84.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p31_e18Test86 : p31_e18Keys86.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p31_e18Test88 : p31_e18Keys88.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p31_e18Test90 : p31_e18Keys90.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p31_e18Test92 : p31_e18Keys92.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p31_e18Test94 : p31_e18Keys94.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p31_e18Test96 : p31_e18Keys96.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p31_e18Test98 : p31_e18Keys98.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p31_e18Test100 : p31_e18Keys100.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p31_e18Test102 : p31_e18Keys102.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p31_e18Test104 : p31_e18Keys104.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p31_e18Test106 : p31_e18Keys106.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p31_e18Test108 : p31_e18Keys108.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p31_e18Test110 : p31_e18Keys110.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p31_e18Test112 : p31_e18Keys112.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p31_e18Test114 : p31_e18Keys114.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p31_e18Test116 : p31_e18Keys116.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p31_e18Test118 : p31_e18Keys118.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p31_e18Test120 : p31_e18Keys120.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p31_e18Test122 : p31_e18Keys122.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p31_e18Test124 : p31_e18Keys124.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p31_e18Test126 : p31_e18Keys126.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p31_e18Test128 : p31_e18Keys128.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p31_e18Test130 : p31_e18Keys130.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p31_e18Test132 : p31_e18Keys132.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p31_e18Test134 : p31_e18Keys134.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p31_e18Test136 : p31_e18Keys136.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p31_e18Test138 : p31_e18Keys138.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p31_e18Test140 : p31_e18Keys140.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p31_e18Test142 : p31_e18Keys142.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p31_e18Test144 : p31_e18Keys144.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p31_e18Test146 : p31_e18Keys146.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p31_e18Test148 : p31_e18Keys148.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p31_e18Test150 : p31_e18Keys150.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p31_e18Test152 : p31_e18Keys152.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p31_e18Test154 : p31_e18Keys154.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p31_e18Test156 : p31_e18Keys156.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p31_e18Test158 : p31_e18Keys158.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel
private def p31_e18Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p31_e18Test160 : p31_e18Keys160.all (acrossTest p31_e18 p31_e18Root) = true := by decide +kernel

theorem p31_e18_checked : AcrossChecked p31_e18 p31_e18Root := by
  apply across_of_test
  rw [show groups = p31_e18Keys0 ++ p31_e18Keys2 ++ p31_e18Keys4 ++ p31_e18Keys6 ++ p31_e18Keys8 ++ p31_e18Keys10 ++ p31_e18Keys12 ++ p31_e18Keys14 ++ p31_e18Keys16 ++ p31_e18Keys18 ++ p31_e18Keys20 ++ p31_e18Keys22 ++ p31_e18Keys24 ++ p31_e18Keys26 ++ p31_e18Keys28 ++ p31_e18Keys30 ++ p31_e18Keys32 ++ p31_e18Keys34 ++ p31_e18Keys36 ++ p31_e18Keys38 ++ p31_e18Keys40 ++ p31_e18Keys42 ++ p31_e18Keys44 ++ p31_e18Keys46 ++ p31_e18Keys48 ++ p31_e18Keys50 ++ p31_e18Keys52 ++ p31_e18Keys54 ++ p31_e18Keys56 ++ p31_e18Keys58 ++ p31_e18Keys60 ++ p31_e18Keys62 ++ p31_e18Keys64 ++ p31_e18Keys66 ++ p31_e18Keys68 ++ p31_e18Keys70 ++ p31_e18Keys72 ++ p31_e18Keys74 ++ p31_e18Keys76 ++ p31_e18Keys78 ++ p31_e18Keys80 ++ p31_e18Keys82 ++ p31_e18Keys84 ++ p31_e18Keys86 ++ p31_e18Keys88 ++ p31_e18Keys90 ++ p31_e18Keys92 ++ p31_e18Keys94 ++ p31_e18Keys96 ++ p31_e18Keys98 ++ p31_e18Keys100 ++ p31_e18Keys102 ++ p31_e18Keys104 ++ p31_e18Keys106 ++ p31_e18Keys108 ++ p31_e18Keys110 ++ p31_e18Keys112 ++ p31_e18Keys114 ++ p31_e18Keys116 ++ p31_e18Keys118 ++ p31_e18Keys120 ++ p31_e18Keys122 ++ p31_e18Keys124 ++ p31_e18Keys126 ++ p31_e18Keys128 ++ p31_e18Keys130 ++ p31_e18Keys132 ++ p31_e18Keys134 ++ p31_e18Keys136 ++ p31_e18Keys138 ++ p31_e18Keys140 ++ p31_e18Keys142 ++ p31_e18Keys144 ++ p31_e18Keys146 ++ p31_e18Keys148 ++ p31_e18Keys150 ++ p31_e18Keys152 ++ p31_e18Keys154 ++ p31_e18Keys156 ++ p31_e18Keys158 ++ p31_e18Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p31_e18Test0, p31_e18Test2, p31_e18Test4, p31_e18Test6, p31_e18Test8, p31_e18Test10, p31_e18Test12, p31_e18Test14, p31_e18Test16, p31_e18Test18, p31_e18Test20, p31_e18Test22, p31_e18Test24, p31_e18Test26, p31_e18Test28, p31_e18Test30, p31_e18Test32, p31_e18Test34, p31_e18Test36, p31_e18Test38, p31_e18Test40, p31_e18Test42, p31_e18Test44, p31_e18Test46, p31_e18Test48, p31_e18Test50, p31_e18Test52, p31_e18Test54, p31_e18Test56, p31_e18Test58, p31_e18Test60, p31_e18Test62, p31_e18Test64, p31_e18Test66, p31_e18Test68, p31_e18Test70, p31_e18Test72, p31_e18Test74, p31_e18Test76, p31_e18Test78, p31_e18Test80, p31_e18Test82, p31_e18Test84, p31_e18Test86, p31_e18Test88, p31_e18Test90, p31_e18Test92, p31_e18Test94, p31_e18Test96, p31_e18Test98, p31_e18Test100, p31_e18Test102, p31_e18Test104, p31_e18Test106, p31_e18Test108, p31_e18Test110, p31_e18Test112, p31_e18Test114, p31_e18Test116, p31_e18Test118, p31_e18Test120, p31_e18Test122, p31_e18Test124, p31_e18Test126, p31_e18Test128, p31_e18Test130, p31_e18Test132, p31_e18Test134, p31_e18Test136, p31_e18Test138, p31_e18Test140, p31_e18Test142, p31_e18Test144, p31_e18Test146, p31_e18Test148, p31_e18Test150, p31_e18Test152, p31_e18Test154, p31_e18Test156, p31_e18Test158, p31_e18Test160]

end Erdos151.Order67.Master
