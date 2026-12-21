import order67_lean.master.Frontier36

/-! Integer prices for the exposed vertices at 36 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p36_front5Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,46509009013,0,169046112622,0,0,[(10,50685396398)],[]⟩
 else ⟨0,0,0,0,46509009013,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,46509009013,0,48051371333,504243876821,0,[(10,171680137687)],[]⟩
 else (if j < 57 then ⟨0,0,-93018018026,0,46509009013,0,187649716227,0,0,[(5,32081792793)],[]⟩
 else ⟨0,0,0,0,46509009013,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-93018018026,0,46509009013,0,104397983916,171889225902,0,[(9,115333525104)],[]⟩
 else ⟨0,-10569814846986,0,0,46509009013,0,156374763523,0,0,[(8,63356745497)],[]⟩)
 else (if j < 62 then ⟨0,-10515594847044,0,0,46509009013,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-10569814846986,0,0,46509009013,0,46509009013,346445000014,0,[(9,173222500007)],[]⟩
 else ⟨-93018018026,0,-372072072103,0,46509009013,0,219731509020,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-93018018026,0,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨-93018018026,0,-186036036051,0,46509009013,0,171369863167,0,0,[(8,64958437503)],[]⟩)
 else (if j < 117 then ⟨0,-11585439504728,-93018018026,0,46509009013,0,139527027038,0,0,[(2,80204481982)],[]⟩
 else (if j < 118 then ⟨0,-11585439504728,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨0,-11585439504728,-93018018026,0,46509009013,0,93919638473,140382464344,0,[(8,125811870547)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-10542270106046,0,0,46509009013,0,147323799880,0,0,[(7,72407709140)],[]⟩
 else ⟨0,-10515594847044,0,0,46509009013,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-10542270106046,0,0,46509009013,0,46509009013,173222500007,0,[(8,173222500007)],[]⟩
 else (if j < 169 then ⟨-186036036051,0,-811535090143,0,46509009013,0,219731509020,0,0,[],[]⟩
 else ⟨-186036036051,0,0,0,46509009013,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-186036036051,0,-279054054077,0,46509009013,0,251176138747,0,0,[(8,21652812501)],[]⟩
 else ⟨-93018018026,-12655284162412,-372072072103,0,46509009013,0,219731509020,0,0,[],[]⟩)
 else (if j < 174 then ⟨-93018018026,-12655284162412,0,0,46509009013,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-93018018026,-12655284162412,-186036036051,0,46509009013,0,150392874180,0,0,[(7,35041578696),(8,34297056144)],[]⟩
 else ⟨0,-11585439504728,-93018018026,0,46509009013,0,166261854366,0,0,[(3,53469654654)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-11585439504728,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨0,-11585439504728,-93018018026,0,46509009013,0,77961168042,126279886811,0,[(7,141770340978)],[]⟩)
 else (if j < 181 then ⟨0,-10515594847044,0,0,46509009013,0,135255848357,0,0,[(6,84475660663)],[]⟩
 else (if j < 182 then ⟨0,-10515594847044,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨0,-10515594847044,0,0,46509009013,0,46509009013,0,0,[(7,173222500007)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-279054054077,0,-1250998108183,0,46509009013,0,219731509020,0,0,[],[]⟩
 else ⟨-279054054077,0,0,0,46509009013,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-279054054077,0,-372072072103,0,46509009013,0,392876006257,173222500007,0,[],[]⟩
 else (if j < 229 then ⟨-186036036051,-13226617320085,-811535090143,0,46509009013,0,219731509020,0,0,[],[]⟩
 else ⟨-186036036051,-13226617320085,0,0,46509009013,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-186036036051,-13226617320085,-279054054077,0,46509009013,0,253964903674,0,0,[(9,19246944445)],[]⟩
 else ⟨-93018018026,-12655284162412,-372072072103,0,46509009013,0,219731509020,0,0,[],[]⟩)
 else (if j < 234 then ⟨-93018018026,-12655284162412,0,0,46509009013,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-93018018026,-12655284162412,-186036036051,0,46509009013,0,132817196663,1818374119,0,[(6,86914312357)],[]⟩
 else ⟨0,-11585439504728,-93018018026,0,46509009013,0,192996681693,0,0,[(6,26734827327)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-11585439504728,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨0,-11585439504728,-93018018026,0,46509009013,0,66236382058,54858261738,0,[(6,153495126962)],[]⟩)
 else (if j < 241 then ⟨0,-10515594847044,0,0,46509009013,0,199440750663,0,0,[(6,84475660663)],[]⟩
 else (if j < 242 then ⟨0,-10515594847044,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨0,-10515594847044,0,0,46509009013,0,46509009013,0,0,[(6,202092916675)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-372072072103,0,-1690461126223,0,46509009013,0,219731509020,0,0,[],[]⟩
 else ⟨-372072072103,0,0,0,46509009013,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-279054054077,-14038678984598,-1250998108183,0,46509009013,0,219731509020,0,0,[],[]⟩
 else (if j < 288 then ⟨-279054054077,-14038678984598,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨-186036036051,-13226617320085,-811535090143,0,46509009013,0,219731509020,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-186036036051,-13226617320085,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨-93018018026,-12655284162412,-372072072103,0,46509009013,0,219731509020,0,0,[],[]⟩)
 else (if j < 294 then ⟨-93018018026,-12655284162412,0,0,46509009013,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-93018018026,-12655284162412,-186036036051,0,46509009013,0,98374300118,693904588998,0,[(10,121357208902)],[]⟩
 else ⟨0,-11585439504728,-93018018026,0,46509009013,0,139527027038,0,0,[(2,80204481982)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-11585439504728,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨0,-11585439504728,-93018018026,0,46509009013,0,46509009013,866112500036,0,[(10,173222500007)],[]⟩)
 else (if j < 301 then ⟨0,-10751054688502,0,0,46509009013,0,118360716225,0,0,[(5,101370792795)],[]⟩
 else (if j < 302 then ⟨0,-10574387639833,0,0,46509009013,0,0,0,0,[],[]⟩
 else ⟨0,-10574387639833,0,0,46509009013,0,46509009013,519667500022,0,[(10,173222500007)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5165542192422,0,-2708137416642,77969419660,141762089360,0,219731509020,0,0,[],[]⟩
 else ⟨9874126378546,0,0,29396396395,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨4573025300469,-10360658073990,-1980072202653,70643265382,149088243638,46509009013,219731509020,0,0,[],[]⟩
 else (if j < 344 then ⟨-915723142571,-2745042960606,0,0,5492867859,46509009013,0,0,0,[],[]⟩
 else ⟨5231189441551,-8136851917949,-692890000029,0,203230375722,46509009013,219731509020,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-2029064150669,-2150234067814,0,5492867859,0,46509009013,0,0,0,[],[]⟩
 else ⟨5324207459577,-7391212671203,-599871982003,0,212243781540,46509009013,104249842349,0,0,[(3,115481666671)],[]⟩)
 else (if j < 352 then ⟨9213342594684,-14727026366394,0,46509009013,0,46509009013,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5417225477602,-6747257828915,-506853963977,0,219731509020,46509009013,46509009013,0,0,[(4,173222500007)],[]⟩
 else ⟨9306360612710,-9554952144150,0,46509009013,0,46509009013,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5510243495628,-5844182410879,-413835945952,0,219731509020,46509009013,46509009013,0,0,[(4,224512117320)],[]⟩
 else ⟨9452729148740,-6377155040991,0,33171379512,0,46509009013,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5211126126180,-320817927926,0,219731509020,46509009013,46509009013,0,0,[(6,181425771662)],[]⟩
 else (if j < 392 then ⟨0,-4166811480418,0,5492867859,0,46509009013,0,0,0,[],[]⟩
 else ⟨5072524174396,0,-3714648792121,77969419660,0,0,453847771033,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨2493117058067,0,0,5492867859,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5224151426649,-11180291593124,-2605571256744,70643265382,149088243638,0,671545298806,0,0,[],[]⟩
 else ⟨1543628337320,-6411122764341,0,131927897516,0,46509009013,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4908441099918,-9546068124840,-1476948503480,28716290451,191015218569,46509009013,479039161769,0,0,[],[]⟩
 else (if j < 404 then ⟨1813330915227,-2865886053498,0,5492867859,0,46509009013,0,0,0,[],[]⟩
 else ⟨5231189441551,-8151499565573,-692890000029,0,205061331675,46509009013,368294304698,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨1239887159132,-2150234067814,0,5492867859,0,46509009013,0,0,0,[],[]⟩
 else ⟨5324207459577,-7451114491045,-599871982003,0,219731509020,46509009013,259034667909,0,0,[(3,115481666671)],[]⟩)
 else (if j < 412 then ⟨9266693112688,-8579941607615,0,33171379512,0,46509009013,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5417225477602,-6747257828915,-506853963977,0,219731509020,46509009013,173601391432,0,0,[(3,183867823088)],[]⟩
 else ⟨9360580612653,-5524877372864,0,5492867859,0,46509009013,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5451634261401,-5963850687004,-487097488736,7326154278,212405354742,46509009013,216332838221,0,0,[(3,262022185210)],[]⟩
 else ⟨9453598630678,-3650476717624,0,5492867859,0,46509009013,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5409391188103,-357448699318,3663077139,216068431881,46509009013,213146406710,0,0,[(3,318198084496)],[]⟩
 else (if j < 452 then ⟨0,-2197156644420,0,0,5492867859,46509009013,0,0,0,[],[]⟩
 else ⟨5101828791510,-12087838963599,-3670691866450,74306342521,0,0,474880660471,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨4377347072602,-5574759366757,0,62928025986,0,0,0,0,0,[],[]⟩
 else ⟨5789297549705,-9484853223956,-1757852072160,0,149088243638,0,700390729702,0,0,[],[]⟩)
 else (if j < 460 then ⟨4774508467241,-5834953891959,0,107920861167,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5438742010011,-8967868115805,-1244299251350,2628827619,217102681401,26408933548,766420097333,0,0,[],[]⟩
 else ⟨8850928180264,-11707138246341,0,75905405408,0,46509009013,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5189128199655,-8278310524920,-755981862874,5257655237,205139735882,46509009013,626906532753,0,0,[],[]⟩
 else ⟨9120324576659,-7678486504582,0,46509009013,0,46509009013,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5324207459577,-7451114491045,-599871982003,0,219731509020,46509009013,543512208904,0,0,[(2,102579234625)],[]⟩
 else (if j < 472 then ⟨9267562594627,-4926861243091,0,5492867859,0,46509009013,0,0,0,[],[]⟩
 else ⟨5417225477602,-6717953211801,-506853963977,0,212405354742,46509009013,458202521270,0,0,[(2,227136932086)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9360580612653,-3343135948822,0,5492867859,0,46509009013,0,0,0,[],[]⟩
 else ⟨5480938878514,-6074201897586,-450466717344,3663077139,205079200463,46509009013,479360974319,0,0,[(2,348031552407)],[]⟩)
 else (if j < 480 then ⟨9453598630678,-2116755590622,0,5492867859,0,46509009013,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5505090090128,-320817927926,0,197753046185,46509009013,451318783013,0,0,[(2,476252327007)],[]⟩
 else ⟨0,-1173715817466,0,5492867859,0,46509009013,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10304486743090,-2779015756195,0,0,0,219731509020,0,0,[],[]⟩
 else ⟨6230373685890,-5706588195367,0,68420893845,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9484853223956,-2339552738155,0,0,0,219731509020,0,0,[],[]⟩
 else (if j < 520 then ⟨9874126378546,-9711038030092,0,29396396395,0,0,0,0,0,[],[]⟩
 else ⟨0,-8665219704822,-1900089720115,0,0,0,219731509020,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨7627498339792,-2745042960606,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-7845586185688,-1460626702075,0,0,0,219731509020,0,0,[],[]⟩)
 else (if j < 528 then ⟨9969788202946,-3952459388271,0,0,0,13337629501,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7073738989238,-1021163684035,0,0,0,219731509020,0,0,[],[]⟩
 else ⟨9267562594627,-2762396156130,0,0,0,46509009013,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6358087003554,-581700665995,0,0,0,219731509020,0,0,[],[]⟩
 else ⟨9360580612653,-1714126630608,0,0,0,46509009013,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5675506092369,-413835945952,0,0,0,219731509020,0,0,[],[]⟩
 else (if j < 540 then ⟨9453598630678,-904669981960,0,0,0,46509009013,0,0,0,[],[]⟩
 else ⟨0,-5280000000000,-320817927926,0,0,0,219731509020,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-254421917895,0,0,0,46509009013,0,0,0,[],[]⟩
 else ⟨-10838873740216,-66629946558776,0,2606894158987,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9484853223956,-2339552738155,0,0,0,219731509020,0,0,[],[]⟩
 else (if j < 580 then ⟨7603916531358,-10760996278998,0,313172627293,0,0,0,0,0,[],[]⟩
 else ⟨0,-8665219704822,-1900089720115,0,0,0,219731509020,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨9811626931913,-2745042960606,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-7845586185688,-1460626702075,0,0,0,219731509020,0,0,[],[]⟩)
 else (if j < 588 then ⟨9758315724043,-2029390974922,0,0,0,22185211203,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7073738989238,-1021163684035,0,0,0,219731509020,0,0,[],[]⟩
 else ⟨9897191587553,-1535180500697,0,6502097171,96967697346,20274467641,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6358087003554,-581700665995,0,0,0,219731509020,0,0,[],[]⟩
 else ⟨9554732056512,-1395822943822,0,20411588061,217698696906,38419365519,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-5822488074344,-413835945952,0,0,0,219731509020,0,0,[],[]⟩
 else (if j < 600 then ⟨9453598630678,-800664411746,0,2818337568,270019133337,46509009013,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-320817927926,0,0,0,219731509020,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-240000000000,0,0,225241780790,46509009013,0,0,0,[],[]⟩
 else ⟨10217685863022,-7068868543180,0,152215815851,0,0,0,0,0,[],[⟨1,2,122,221019140021⟩]⟩)
 else (if j < 641 then ⟨0,-8665219704822,-1900089720115,0,0,0,219731509020,0,0,[],[]⟩
 else (if j < 644 then ⟨10993273784756,-2331883635955,0,0,0,0,0,0,0,[],[⟨1,2,122,182042124748⟩]⟩
 else ⟨0,-7864421044751,-1460626702075,0,0,0,219731509020,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨11242540568346,-1646057657493,0,2454454444,0,0,0,0,0,[],[⟨1,2,122,170121083674⟩]⟩
 else ⟨0,-7095497331132,-1021163684035,0,0,0,219731509020,0,0,[],[]⟩)
 else (if j < 652 then ⟨10403078873952,-1487979219461,0,0,0,12494002730,0,0,0,[],[⟨2,1,286,117751266924⟩]⟩
 else (if j < 653 then ⟨0,-6460216154307,-581700665995,0,0,0,219731509020,0,0,[],[]⟩
 else ⟨10530194327900,-963761792537,0,0,0,13337629501,0,0,0,[],[⟨2,1,286,124790029634⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-5969470056318,-413835945952,0,0,0,219731509020,0,0,[],[]⟩
 else ⟨10085875663940,-519633392758,0,0,0,17974677615,0,0,0,[],[⟨2,1,286,131869962865⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-320817927926,0,0,0,219731509020,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-467618695632,0,0,0,46509009013,0,0,0,[],[⟨2,1,286,132808599903⟩]⟩
 else ⟨11213367432625,-2856372648730,0,0,0,0,0,0,0,[],[⟨1,2,156,267461164421⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨11233563792987,-2285332630695,0,0,0,0,0,0,0,[],[⟨1,2,156,212844921173⟩,⟨1,1,162,72821657664⟩]⟩
 else ⟨10943514027723,-1798821837829,0,0,0,0,0,0,0,[],[⟨1,2,156,10708233927⟩,⟨1,1,162,285561140511⟩]⟩)
 else (if j < 717 then ⟨11032762108300,-1298074801780,0,0,0,0,0,0,0,[],[⟨1,1,162,305092639641⟩]⟩
 else (if j < 721 then ⟨8455851459051,-1232219763637,0,5492867859,309318885510,0,0,0,0,[],[⟨1,1,162,72514143681⟩]⟩
 else ⟨0,-833216967813,0,0,357825992842,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3691279054149,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨10488638957360,-3372049133089,0,0,0,0,0,0,0,[],[⟨1,2,186,408873246645⟩]⟩
 else ⟨10404970908970,-3129833035681,0,5987387368,0,0,0,0,0,[],[⟨1,2,186,424971617579⟩]⟩))
 else (if j < 777 then ⟨10325623914119,-2882215621349,0,11974774736,0,0,0,0,0,[],[⟨1,2,186,440529856821⟩]⟩
 else (if j < 781 then ⟨7654324915626,-2169912927428,0,35931955885,0,0,0,0,0,[],[⟨1,2,186,384461856810⟩]⟩
 else ⟨0,-1672947890848,0,0,0,0,0,0,0,[],[⟨1,2,186,409816759567⟩]⟩))))))))

def p36_front5 : Book := ⟨36,true,false,80120719856539,-131729858731040,30336590802258,705703536073,13200000000,1190462491548401,46509009013,5492867859,⟨80,14,5,0,0,0,0,170⟩,p36_front5Rates⟩
def p36_front5Root : AcrossRates := ⟨0,0,0,1280000000000,-7115211130714,7115211130714,3,24⟩
def p36_front5Ext : FrontRates := ⟨120000000000,6260379485060,854831645654,27355932660923⟩

theorem p36_front5_upper : weightedUpper p36_front5 = -2805985707770 := by decide +kernel

theorem p36_front5_private : PrivOK p36_front5 := by
  have a : groups.all (fun p => (p36_front5.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_front5Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_front5Test0 : p36_front5Keys0.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_front5Test2 : p36_front5Keys2.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_front5Test4 : p36_front5Keys4.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_front5Test6 : p36_front5Keys6.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_front5Test8 : p36_front5Keys8.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_front5Test10 : p36_front5Keys10.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_front5Test12 : p36_front5Keys12.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_front5Test14 : p36_front5Keys14.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_front5Test16 : p36_front5Keys16.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_front5Test18 : p36_front5Keys18.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_front5Test20 : p36_front5Keys20.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_front5Test22 : p36_front5Keys22.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_front5Test24 : p36_front5Keys24.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_front5Test26 : p36_front5Keys26.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_front5Test28 : p36_front5Keys28.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_front5Test30 : p36_front5Keys30.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_front5Test32 : p36_front5Keys32.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_front5Test34 : p36_front5Keys34.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_front5Test36 : p36_front5Keys36.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_front5Test38 : p36_front5Keys38.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_front5Test40 : p36_front5Keys40.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_front5Test42 : p36_front5Keys42.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_front5Test44 : p36_front5Keys44.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_front5Test46 : p36_front5Keys46.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_front5Test48 : p36_front5Keys48.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_front5Test50 : p36_front5Keys50.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_front5Test52 : p36_front5Keys52.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_front5Test54 : p36_front5Keys54.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_front5Test56 : p36_front5Keys56.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_front5Test58 : p36_front5Keys58.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_front5Test60 : p36_front5Keys60.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_front5Test62 : p36_front5Keys62.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_front5Test64 : p36_front5Keys64.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_front5Test66 : p36_front5Keys66.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_front5Test68 : p36_front5Keys68.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_front5Test70 : p36_front5Keys70.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_front5Test72 : p36_front5Keys72.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_front5Test74 : p36_front5Keys74.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_front5Test76 : p36_front5Keys76.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_front5Test78 : p36_front5Keys78.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_front5Test80 : p36_front5Keys80.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_front5Test82 : p36_front5Keys82.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_front5Test84 : p36_front5Keys84.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_front5Test86 : p36_front5Keys86.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_front5Test88 : p36_front5Keys88.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_front5Test90 : p36_front5Keys90.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_front5Test92 : p36_front5Keys92.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_front5Test94 : p36_front5Keys94.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_front5Test96 : p36_front5Keys96.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_front5Test98 : p36_front5Keys98.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_front5Test100 : p36_front5Keys100.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_front5Test102 : p36_front5Keys102.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_front5Test104 : p36_front5Keys104.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_front5Test106 : p36_front5Keys106.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_front5Test108 : p36_front5Keys108.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_front5Test110 : p36_front5Keys110.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_front5Test112 : p36_front5Keys112.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_front5Test114 : p36_front5Keys114.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_front5Test116 : p36_front5Keys116.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_front5Test118 : p36_front5Keys118.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_front5Test120 : p36_front5Keys120.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_front5Test122 : p36_front5Keys122.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_front5Test124 : p36_front5Keys124.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_front5Test126 : p36_front5Keys126.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_front5Test128 : p36_front5Keys128.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_front5Test130 : p36_front5Keys130.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_front5Test132 : p36_front5Keys132.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_front5Test134 : p36_front5Keys134.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_front5Test136 : p36_front5Keys136.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_front5Test138 : p36_front5Keys138.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_front5Test140 : p36_front5Keys140.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_front5Test142 : p36_front5Keys142.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_front5Test144 : p36_front5Keys144.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_front5Test146 : p36_front5Keys146.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_front5Test148 : p36_front5Keys148.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_front5Test150 : p36_front5Keys150.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_front5Test152 : p36_front5Keys152.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_front5Test154 : p36_front5Keys154.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_front5Test156 : p36_front5Keys156.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_front5Test158 : p36_front5Keys158.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel
private def p36_front5Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_front5Test160 : p36_front5Keys160.all (frontier36Test p36_front5 p36_front5Root p36_front5Ext) = true := by decide +kernel

theorem p36_front5_checked : Frontier36Checked p36_front5 p36_front5Root p36_front5Ext := by
  apply frontier36_of_test
  rw [show groups = p36_front5Keys0 ++ p36_front5Keys2 ++ p36_front5Keys4 ++ p36_front5Keys6 ++ p36_front5Keys8 ++ p36_front5Keys10 ++ p36_front5Keys12 ++ p36_front5Keys14 ++ p36_front5Keys16 ++ p36_front5Keys18 ++ p36_front5Keys20 ++ p36_front5Keys22 ++ p36_front5Keys24 ++ p36_front5Keys26 ++ p36_front5Keys28 ++ p36_front5Keys30 ++ p36_front5Keys32 ++ p36_front5Keys34 ++ p36_front5Keys36 ++ p36_front5Keys38 ++ p36_front5Keys40 ++ p36_front5Keys42 ++ p36_front5Keys44 ++ p36_front5Keys46 ++ p36_front5Keys48 ++ p36_front5Keys50 ++ p36_front5Keys52 ++ p36_front5Keys54 ++ p36_front5Keys56 ++ p36_front5Keys58 ++ p36_front5Keys60 ++ p36_front5Keys62 ++ p36_front5Keys64 ++ p36_front5Keys66 ++ p36_front5Keys68 ++ p36_front5Keys70 ++ p36_front5Keys72 ++ p36_front5Keys74 ++ p36_front5Keys76 ++ p36_front5Keys78 ++ p36_front5Keys80 ++ p36_front5Keys82 ++ p36_front5Keys84 ++ p36_front5Keys86 ++ p36_front5Keys88 ++ p36_front5Keys90 ++ p36_front5Keys92 ++ p36_front5Keys94 ++ p36_front5Keys96 ++ p36_front5Keys98 ++ p36_front5Keys100 ++ p36_front5Keys102 ++ p36_front5Keys104 ++ p36_front5Keys106 ++ p36_front5Keys108 ++ p36_front5Keys110 ++ p36_front5Keys112 ++ p36_front5Keys114 ++ p36_front5Keys116 ++ p36_front5Keys118 ++ p36_front5Keys120 ++ p36_front5Keys122 ++ p36_front5Keys124 ++ p36_front5Keys126 ++ p36_front5Keys128 ++ p36_front5Keys130 ++ p36_front5Keys132 ++ p36_front5Keys134 ++ p36_front5Keys136 ++ p36_front5Keys138 ++ p36_front5Keys140 ++ p36_front5Keys142 ++ p36_front5Keys144 ++ p36_front5Keys146 ++ p36_front5Keys148 ++ p36_front5Keys150 ++ p36_front5Keys152 ++ p36_front5Keys154 ++ p36_front5Keys156 ++ p36_front5Keys158 ++ p36_front5Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_front5Test0, p36_front5Test2, p36_front5Test4, p36_front5Test6, p36_front5Test8, p36_front5Test10, p36_front5Test12, p36_front5Test14, p36_front5Test16, p36_front5Test18, p36_front5Test20, p36_front5Test22, p36_front5Test24, p36_front5Test26, p36_front5Test28, p36_front5Test30, p36_front5Test32, p36_front5Test34, p36_front5Test36, p36_front5Test38, p36_front5Test40, p36_front5Test42, p36_front5Test44, p36_front5Test46, p36_front5Test48, p36_front5Test50, p36_front5Test52, p36_front5Test54, p36_front5Test56, p36_front5Test58, p36_front5Test60, p36_front5Test62, p36_front5Test64, p36_front5Test66, p36_front5Test68, p36_front5Test70, p36_front5Test72, p36_front5Test74, p36_front5Test76, p36_front5Test78, p36_front5Test80, p36_front5Test82, p36_front5Test84, p36_front5Test86, p36_front5Test88, p36_front5Test90, p36_front5Test92, p36_front5Test94, p36_front5Test96, p36_front5Test98, p36_front5Test100, p36_front5Test102, p36_front5Test104, p36_front5Test106, p36_front5Test108, p36_front5Test110, p36_front5Test112, p36_front5Test114, p36_front5Test116, p36_front5Test118, p36_front5Test120, p36_front5Test122, p36_front5Test124, p36_front5Test126, p36_front5Test128, p36_front5Test130, p36_front5Test132, p36_front5Test134, p36_front5Test136, p36_front5Test138, p36_front5Test140, p36_front5Test142, p36_front5Test144, p36_front5Test146, p36_front5Test148, p36_front5Test150, p36_front5Test152, p36_front5Test154, p36_front5Test156, p36_front5Test158, p36_front5Test160]

end Erdos151.Order67.Master
