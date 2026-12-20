import order67_lean.master.CleanCheck

/-! Integer prices for H = 34 at 26 ≤ E ≤ 30. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p34_clean26Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-152168886995,0,5973174931,0,75970397909,0,0,[(10,69422715740)],[]⟩
 else ⟨0,0,0,0,50557372944,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,5973174931,0,6340919072,0,0,[(10,38988938341)],[]⟩
 else (if j < 57 then ⟨0,0,-164115236857,0,5973174931,0,82505752664,0,0,[],[]⟩
 else ⟨-5416042816558,0,0,0,5973174931,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-11946349862,0,5973174931,0,9517095363,0,0,[(9,34800140232)],[]⟩
 else ⟨0,-859075585399,-152168886995,0,5973174931,0,78443852939,0,0,[(9,73313245677)],[]⟩)
 else (if j < 62 then ⟨0,-5557943629477,0,0,5973174931,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-859075585399,0,0,5973174931,0,6343080511,0,0,[(9,39497937456)],[]⟩
 else ⟨-11946349862,0,-176061586720,0,5973174931,0,90137580780,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2384317351682,0,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨-11946349862,0,-23892699725,0,5973174931,0,12722407922,16245480622,0,[(8,31594827672)],[]⟩)
 else (if j < 117 then ⟨0,-900185227273,-164115236857,0,5973174931,0,84940450963,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-4942535516283,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨0,-900185227273,-11946349862,0,5973174931,0,9257053645,0,0,[(8,36982071660)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-847129235537,-152168886995,0,5973174931,0,80825153826,0,0,[],[]⟩
 else ⟨0,-2558218164601,0,0,5973174931,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-847129235537,0,0,5973174931,0,6244170203,0,0,[(8,40134186349)],[]⟩
 else (if j < 169 then ⟨-23892699725,0,-188007936582,0,5973174931,0,99089525470,0,0,[],[]⟩
 else ⟨-1373742196724,0,0,0,5973174931,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-23892699725,0,-35839049587,0,5973174931,0,16651070357,33838137234,0,[(7,27666165238)],[]⟩
 else ⟨-11946349862,-965187568871,-176061586720,0,5973174931,0,91888894505,0,0,[],[]⟩)
 else (if j < 174 then ⟨-1680969917109,-965187568871,0,0,5973174931,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-11946349862,-965187568871,-23892699725,0,5973174931,0,11791466333,8511932873,0,[(7,32525769261)],[]⟩
 else ⟨0,-900185227273,-164115236857,0,5973174931,0,86456796598,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2266514108004,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨0,-900185227273,-11946349862,0,5973174931,0,8139919651,0,0,[(7,36177315943)],[]⟩)
 else (if j < 181 then ⟨0,-1879694524793,-152168886995,0,5973174931,0,30567649793,0,0,[(9,13749585801)],[]⟩
 else (if j < 182 then ⟨0,-1579643009642,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨0,-835182885675,0,0,5973174931,0,5973174931,0,0,[(7,40952220640)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-35839049587,0,-199954286444,0,5973174931,0,109571454719,0,0,[],[]⟩
 else ⟨-868454619244,0,0,0,5973174931,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-35839049587,0,-47785399449,0,5973174931,0,25276838110,31105486804,0,[(6,19040397485)],[]⟩
 else (if j < 229 then ⟨-23892699725,-1021885548669,-188007936582,0,5973174931,0,99554291940,0,0,[],[]⟩
 else ⟨-23892699725,-3640041190722,0,0,5973174931,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-23892699725,-1021885548669,-35839049587,0,5973174931,0,17075868438,20967872312,0,[(6,27241367157)],[]⟩
 else ⟨-11946349862,-965187568871,-176061586720,0,5973174931,0,91482852202,0,0,[],[]⟩)
 else (if j < 234 then ⟨-11946349862,-1962863701545,0,0,5973174931,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-11946349862,-965187568871,-23892699725,0,5973174931,0,10668460174,21416815693,0,[(6,33648775420)],[]⟩
 else ⟨0,-900185227273,-164115236857,0,5973174931,0,85898724318,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1395840305244,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨0,-900185227273,-11946349862,0,5973174931,0,7272008366,3800020347,0,[(6,37045227229)],[]⟩)
 else (if j < 241 then ⟨0,-1374297659837,-152168886995,0,5973174931,0,35741833104,0,0,[(9,8575402491)],[]⟩
 else (if j < 242 then ⟨0,-1106355432163,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨0,-835182885675,0,0,5973174931,0,5973174931,0,0,[(6,38344060663)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-47785399449,0,-211900636306,0,5973174931,0,121623597233,0,0,[],[]⟩
 else ⟨-565282072757,0,0,0,5973174931,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-35839049587,-1082735709366,-199954286444,0,5973174931,0,107103206096,0,0,[],[]⟩
 else (if j < 288 then ⟨-35839049587,-2952954978355,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨-23892699725,-1030189910468,-188007936582,0,5973174931,0,94971017844,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-23892699725,-1647266945223,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨-11946349862,-965187568871,-176061586720,0,5973174931,0,86326139185,0,0,[],[]⟩)
 else (if j < 294 then ⟨-370275047963,-965187568871,0,0,5973174931,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-11946349862,-965187568871,-23892699725,0,5973174931,0,9035821281,211030921435,0,[(10,35281414314)],[]⟩
 else ⟨0,-1257915655285,-164115236857,0,5973174931,0,38716268509,0,0,[(9,5600967086)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-305272706366,-900185227273,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨0,-900185227273,-11946349862,0,5973174931,0,5973174931,230064363980,0,[(10,38344060663)],[]⟩)
 else (if j < 301 then ⟨0,-1081272449208,-152168886995,0,5973174931,0,42209562242,0,0,[(9,2107673353)],[]⟩
 else (if j < 302 then ⟨0,-835182885675,0,0,5973174931,0,0,0,0,[],[]⟩
 else ⟨0,-835182885675,0,0,5973174931,0,6226528065,239477182506,0,[(10,38090707530)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨325342452710,0,-784556535180,44317235594,0,5973174931,216970003109,0,0,[(10,14819961506)],[]⟩
 else ⟨52343353994,0,0,0,0,5973174931,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨337288802572,-1250569673644,-772610185318,44317235594,0,5973174931,178268090303,0,0,[],[]⟩
 else (if j < 344 then ⟨667933987603,-3417319834711,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨349235152434,-1197186222934,-760663835456,44317235594,0,5973174931,143019269234,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨679880337466,-1594440633609,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨361181502296,-1143802772225,-748717485593,44317235594,0,5973174931,111223539902,0,0,[],[]⟩)
 else (if j < 352 then ⟨691826687328,-941333987603,0,0,0,5973174931,0,0,0,[],[]⟩
 else (if j < 353 then ⟨373127852159,-1161328445026,-736771135731,44317235594,0,5973174931,71062715056,0,0,[(4,57214252080)],[]⟩
 else ⟨703773037190,-592990168733,0,0,0,5973174931,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨551419536460,-641664581891,-568032494350,23524068790,16546206868,5973174931,82892944042,0,0,[],[]⟩
 else ⟨715719387052,-379205337466,0,0,0,5973174931,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-351642514423,-518165570681,11756741369,21152717744,5973174931,67751133556,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-232700000000,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨408966901745,0,-796502885042,44317235594,0,0,318331975285,0,0,[(10,5949209935)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨306340048209,0,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨420913251608,-1302915076245,-784556535180,44317235594,0,0,251287696616,0,0,[(10,7668812133)],[]⟩
 else ⟨632094938017,-2943982851240,0,5973174931,0,5973174931,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨337288802572,-1249531625535,-772610185318,44317235594,0,5973174931,192409643018,0,0,[],[]⟩
 else (if j < 404 then ⟨667933987603,-1331959917355,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨349235152434,-1196148174826,-760663835456,44317235594,0,5973174931,143191108225,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨679880337466,-822493755739,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨361181502296,-1221045131245,-748717485593,44317235594,0,5973174931,79582109255,0,0,[],[]⟩)
 else (if j < 412 then ⟨691826687328,-557650490702,0,0,0,5973174931,0,0,0,[],[]⟩
 else (if j < 413 then ⟨489697339533,-808268635385,-625804649385,29746049673,14571185922,5973174931,102080999125,0,0,[(2,979874248),(10,20215053335)],[]⟩
 else ⟨703773037190,-362112134986,0,0,0,5973174931,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨601980301536,-510336554827,-530111920543,17203973155,18581633684,5973174931,84792565358,0,0,[(2,3645934580)],[]⟩
 else ⟨715719387052,-227771114555,0,0,0,5973174931,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-291830589118,-518165570681,5032381508,33348201419,5973174931,78758194368,0,0,[(10,25469240248)],[]⟩
 else (if j < 452 then ⟨0,-128400000000,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨408966901745,-1355260478846,-796502885042,44317235594,0,0,380266482418,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨620148588154,-2458699517906,0,5973174931,0,5973174931,0,0,0,[],[]⟩
 else ⟨420913251608,-1301877028136,-784556535180,44317235594,0,0,278843151443,0,0,[],[]⟩)
 else (if j < 460 then ⟨632094938017,-1182969524793,0,5973174931,0,5973174931,0,0,0,[],[]⟩
 else (if j < 461 then ⟨337288802572,-1248493577427,-772610185318,44317235594,0,5973174931,192875050555,0,0,[],[]⟩
 else ⟨667933987603,-658173278237,0,0,0,5973174931,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨349235152434,-1195110126717,-760663835456,44317235594,0,5973174931,119972909781,0,0,[],[]⟩
 else ⟨679880337466,-452520316804,0,0,0,5973174931,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨455338985560,-884516364342,-654560002330,32547550187,11769685408,5973174931,127468855051,0,0,[],[]⟩
 else (if j < 472 then ⟨691826687328,-324350000000,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨572895276401,-662672245866,-563406196734,19346307564,24970928030,5973174931,111383408021,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨703773037190,-208193445822,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨584841626263,-476210039807,-530111920543,8672344400,35644891194,5973174931,88742129489,0,0,[],[]⟩)
 else (if j < 480 then ⟨715719387052,-119603812475,0,0,0,5973174931,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-351197115793,-518165570681,5032381508,39284854086,5973174931,120049806649,0,0,[(9,11854600513)],[]⟩
 else ⟨0,-50175000000,0,0,0,5973174931,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-410718794032,-601790019717,0,0,0,44317235594,0,0,[],[]⟩
 else ⟨31824786516,-2481496583990,0,91459999998,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-320202735997,-589843669855,0,0,0,44317235594,0,0,[],[]⟩
 else (if j < 520 then ⟨775451136364,-541781267218,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-239751440978,-577897319992,0,0,0,44317235594,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨667933987603,-361279958678,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨0,-196947737865,-565950970130,0,0,0,44317235594,0,0,[],[]⟩)
 else (if j < 528 then ⟨679880337466,-262536253444,0,0,0,5973174931,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-154144034752,-554004620268,0,0,0,44317235594,0,0,[],[]⟩
 else ⟨691826687328,-189966993802,0,0,0,5973174931,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-113628099174,-542058270406,0,0,0,44317235594,0,0,[],[]⟩
 else ⟨703773037190,-111965810704,0,0,0,5973174931,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-80706749311,-530111920543,0,0,0,44317235594,0,0,[],[]⟩
 else (if j < 540 then ⟨575263498623,-32921349862,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨0,-47785399449,-518165570681,0,0,0,44317235594,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,5973174931,0,0,0,[],[]⟩
 else ⟨-41262045375,-2700757079665,0,100595853985,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-318321149151,-589843669855,0,0,0,44317235594,0,0,[],[]⟩
 else (if j < 580 then ⟨722070629024,-393214655346,0,6672563417,0,0,0,0,0,[],[]⟩
 else ⟨0,-227805091116,-577897319992,0,0,0,44317235594,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨787397486226,-191966041529,0,0,9499039342,0,0,0,0,[],[]⟩
 else ⟨0,-185001388003,-565950970130,0,0,0,44317235594,0,0,[],[]⟩)
 else (if j < 588 then ⟨661960812672,-238759962383,0,4479881198,8788193754,5973174931,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-142197684890,-554004620268,0,0,0,44317235594,0,0,[],[]⟩
 else ⟨691826687328,-106358635303,0,0,2588022356,5973174931,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-101681749311,-542058270406,0,0,0,44317235594,0,0,[],[]⟩
 else ⟨703773037190,-65842699725,0,0,5940871786,5973174931,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-68760399449,-530111920543,0,0,0,44317235594,0,0,[],[]⟩
 else (if j < 600 then ⟨715719387052,-32921349862,0,0,9288052194,5973174931,0,0,0,[],[]⟩
 else ⟨0,-35839049587,-518165570681,0,0,0,44317235594,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,10487500000,5973174931,0,0,0,[],[]⟩
 else ⟨804287322606,-438409095083,0,8583415769,0,0,0,0,0,[],[⟨1,2,122,16250585399⟩]⟩)
 else (if j < 641 then ⟨0,-225923504270,-577897319992,0,0,0,44317235594,0,0,[],[]⟩
 else (if j < 644 then ⟨880748817723,-183336361086,0,0,0,0,0,0,0,[],[⟨1,2,122,15558555249⟩]⟩
 else ⟨0,-173055038141,-565950970130,0,0,0,44317235594,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨827113877410,-148106887052,0,0,0,0,0,0,0,[],[⟨2,1,286,9256680441⟩]⟩
 else ⟨0,-130251335028,-554004620268,0,0,0,44317235594,0,0,[],[]⟩)
 else (if j < 652 then ⟨712177005192,-121347091545,0,0,0,5973174931,0,0,0,[],[⟨2,1,286,6783439288⟩]⟩
 else (if j < 653 then ⟨0,-89735399449,-542058270406,0,0,0,44317235594,0,0,[],[]⟩
 else ⟨717438825758,-74053443526,0,0,0,5973174931,0,0,0,[],[⟨2,1,286,6270092975⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-56814049587,-530111920543,0,0,0,44317235594,0,0,[],[]⟩
 else ⟨735221852255,-41641296941,0,0,0,5973174931,0,0,0,[],[⟨2,1,286,6500821734⟩]⟩)
 else (if j < 661 then ⟨0,-23892699725,-518165570681,0,0,0,44317235594,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-22052474036,0,0,0,5973174931,0,0,0,[],[⟨2,1,286,7714338313⟩]⟩
 else ⟨830732380624,-216674471993,0,0,0,0,0,0,0,[],[⟨1,1,162,21667447199⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨855182162534,-148389170110,0,0,0,0,0,0,0,[],[⟨1,2,156,9377574036⟩,⟨1,1,162,9164015152⟩]⟩
 else ⟨848316907713,-111080165289,0,0,0,0,0,0,0,[],[⟨1,1,162,18513360882⟩]⟩)
 else (if j < 717 then ⟨728853409091,-74053443526,0,0,0,5973174931,0,0,0,[],[⟨1,1,162,12540185950⟩]⟩
 else (if j < 721 then ⟨721573062170,-39028354958,0,0,9813511711,5973174931,0,0,0,[],[⟨1,1,162,2926837559⟩]⟩
 else ⟨0,-80295051628,0,0,21252934385,5973174931,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨815373106061,-185133608815,0,0,0,0,0,0,0,[],[⟨1,2,186,18513360882⟩]⟩
 else (if j < 769 then ⟨815721969697,-206094318182,0,0,0,0,0,0,0,[],[⟨1,2,186,24312103994⟩]⟩
 else ⟨815442366850,-230197359963,0,0,0,0,0,0,0,[],[⟨1,2,186,30425080349⟩]⟩))
 else (if j < 777 then ⟨831051317149,-174857636019,0,0,0,0,0,0,0,[],[⟨1,2,186,28593780131⟩]⟩
 else (if j < 781 then ⟨844924349174,-128197503444,0,0,0,0,0,0,0,[],[⟨1,2,186,27630439050⟩]⟩
 else ⟨0,-87227570931,0,0,0,519024054,0,0,0,[],[⟨1,2,186,26172701300⟩]⟩))))))))

def p34_clean26 : Book := ⟨34,true,false,5783859090909,-6875802720386,185248243802,-152168886995,1885714286,18938645764463,5973174931,0,⟨114,13,9,1,0,0,0,0⟩,p34_clean26Rates⟩
def p34_clean26Root : AcrossRates := ⟨8000000000,1654002177,86008113194,89809207743,-547189186582,650885238825,5,30⟩

theorem p34_clean26_upper : weightedUpper p34_clean26 = -311565054971 := by decide +kernel

theorem p34_clean26_private : PrivOK p34_clean26 := by
  have a : groups.all (fun p => (p34_clean26.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_clean26Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_clean26Test0 : p34_clean26Keys0.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_clean26Test2 : p34_clean26Keys2.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_clean26Test4 : p34_clean26Keys4.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_clean26Test6 : p34_clean26Keys6.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_clean26Test8 : p34_clean26Keys8.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_clean26Test10 : p34_clean26Keys10.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_clean26Test12 : p34_clean26Keys12.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_clean26Test14 : p34_clean26Keys14.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_clean26Test16 : p34_clean26Keys16.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_clean26Test18 : p34_clean26Keys18.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_clean26Test20 : p34_clean26Keys20.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_clean26Test22 : p34_clean26Keys22.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_clean26Test24 : p34_clean26Keys24.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_clean26Test26 : p34_clean26Keys26.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_clean26Test28 : p34_clean26Keys28.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_clean26Test30 : p34_clean26Keys30.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_clean26Test32 : p34_clean26Keys32.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_clean26Test34 : p34_clean26Keys34.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_clean26Test36 : p34_clean26Keys36.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_clean26Test38 : p34_clean26Keys38.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_clean26Test40 : p34_clean26Keys40.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_clean26Test42 : p34_clean26Keys42.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_clean26Test44 : p34_clean26Keys44.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_clean26Test46 : p34_clean26Keys46.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_clean26Test48 : p34_clean26Keys48.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_clean26Test50 : p34_clean26Keys50.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_clean26Test52 : p34_clean26Keys52.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_clean26Test54 : p34_clean26Keys54.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_clean26Test56 : p34_clean26Keys56.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_clean26Test58 : p34_clean26Keys58.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_clean26Test60 : p34_clean26Keys60.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_clean26Test62 : p34_clean26Keys62.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_clean26Test64 : p34_clean26Keys64.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_clean26Test66 : p34_clean26Keys66.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_clean26Test68 : p34_clean26Keys68.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_clean26Test70 : p34_clean26Keys70.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_clean26Test72 : p34_clean26Keys72.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_clean26Test74 : p34_clean26Keys74.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_clean26Test76 : p34_clean26Keys76.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_clean26Test78 : p34_clean26Keys78.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_clean26Test80 : p34_clean26Keys80.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_clean26Test82 : p34_clean26Keys82.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_clean26Test84 : p34_clean26Keys84.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_clean26Test86 : p34_clean26Keys86.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_clean26Test88 : p34_clean26Keys88.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_clean26Test90 : p34_clean26Keys90.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_clean26Test92 : p34_clean26Keys92.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_clean26Test94 : p34_clean26Keys94.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_clean26Test96 : p34_clean26Keys96.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_clean26Test98 : p34_clean26Keys98.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_clean26Test100 : p34_clean26Keys100.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_clean26Test102 : p34_clean26Keys102.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_clean26Test104 : p34_clean26Keys104.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_clean26Test106 : p34_clean26Keys106.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_clean26Test108 : p34_clean26Keys108.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_clean26Test110 : p34_clean26Keys110.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_clean26Test112 : p34_clean26Keys112.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_clean26Test114 : p34_clean26Keys114.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_clean26Test116 : p34_clean26Keys116.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_clean26Test118 : p34_clean26Keys118.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_clean26Test120 : p34_clean26Keys120.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_clean26Test122 : p34_clean26Keys122.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_clean26Test124 : p34_clean26Keys124.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_clean26Test126 : p34_clean26Keys126.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_clean26Test128 : p34_clean26Keys128.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_clean26Test130 : p34_clean26Keys130.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_clean26Test132 : p34_clean26Keys132.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_clean26Test134 : p34_clean26Keys134.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_clean26Test136 : p34_clean26Keys136.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_clean26Test138 : p34_clean26Keys138.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_clean26Test140 : p34_clean26Keys140.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_clean26Test142 : p34_clean26Keys142.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_clean26Test144 : p34_clean26Keys144.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_clean26Test146 : p34_clean26Keys146.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_clean26Test148 : p34_clean26Keys148.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_clean26Test150 : p34_clean26Keys150.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_clean26Test152 : p34_clean26Keys152.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_clean26Test154 : p34_clean26Keys154.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_clean26Test156 : p34_clean26Keys156.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_clean26Test158 : p34_clean26Keys158.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel
private def p34_clean26Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_clean26Test160 : p34_clean26Keys160.all (cleanTest p34_clean26 p34_clean26Root) = true := by decide +kernel

theorem p34_clean26_checked : CleanChecked p34_clean26 p34_clean26Root := by
  apply clean_of_test
  rw [show groups = p34_clean26Keys0 ++ p34_clean26Keys2 ++ p34_clean26Keys4 ++ p34_clean26Keys6 ++ p34_clean26Keys8 ++ p34_clean26Keys10 ++ p34_clean26Keys12 ++ p34_clean26Keys14 ++ p34_clean26Keys16 ++ p34_clean26Keys18 ++ p34_clean26Keys20 ++ p34_clean26Keys22 ++ p34_clean26Keys24 ++ p34_clean26Keys26 ++ p34_clean26Keys28 ++ p34_clean26Keys30 ++ p34_clean26Keys32 ++ p34_clean26Keys34 ++ p34_clean26Keys36 ++ p34_clean26Keys38 ++ p34_clean26Keys40 ++ p34_clean26Keys42 ++ p34_clean26Keys44 ++ p34_clean26Keys46 ++ p34_clean26Keys48 ++ p34_clean26Keys50 ++ p34_clean26Keys52 ++ p34_clean26Keys54 ++ p34_clean26Keys56 ++ p34_clean26Keys58 ++ p34_clean26Keys60 ++ p34_clean26Keys62 ++ p34_clean26Keys64 ++ p34_clean26Keys66 ++ p34_clean26Keys68 ++ p34_clean26Keys70 ++ p34_clean26Keys72 ++ p34_clean26Keys74 ++ p34_clean26Keys76 ++ p34_clean26Keys78 ++ p34_clean26Keys80 ++ p34_clean26Keys82 ++ p34_clean26Keys84 ++ p34_clean26Keys86 ++ p34_clean26Keys88 ++ p34_clean26Keys90 ++ p34_clean26Keys92 ++ p34_clean26Keys94 ++ p34_clean26Keys96 ++ p34_clean26Keys98 ++ p34_clean26Keys100 ++ p34_clean26Keys102 ++ p34_clean26Keys104 ++ p34_clean26Keys106 ++ p34_clean26Keys108 ++ p34_clean26Keys110 ++ p34_clean26Keys112 ++ p34_clean26Keys114 ++ p34_clean26Keys116 ++ p34_clean26Keys118 ++ p34_clean26Keys120 ++ p34_clean26Keys122 ++ p34_clean26Keys124 ++ p34_clean26Keys126 ++ p34_clean26Keys128 ++ p34_clean26Keys130 ++ p34_clean26Keys132 ++ p34_clean26Keys134 ++ p34_clean26Keys136 ++ p34_clean26Keys138 ++ p34_clean26Keys140 ++ p34_clean26Keys142 ++ p34_clean26Keys144 ++ p34_clean26Keys146 ++ p34_clean26Keys148 ++ p34_clean26Keys150 ++ p34_clean26Keys152 ++ p34_clean26Keys154 ++ p34_clean26Keys156 ++ p34_clean26Keys158 ++ p34_clean26Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_clean26Test0, p34_clean26Test2, p34_clean26Test4, p34_clean26Test6, p34_clean26Test8, p34_clean26Test10, p34_clean26Test12, p34_clean26Test14, p34_clean26Test16, p34_clean26Test18, p34_clean26Test20, p34_clean26Test22, p34_clean26Test24, p34_clean26Test26, p34_clean26Test28, p34_clean26Test30, p34_clean26Test32, p34_clean26Test34, p34_clean26Test36, p34_clean26Test38, p34_clean26Test40, p34_clean26Test42, p34_clean26Test44, p34_clean26Test46, p34_clean26Test48, p34_clean26Test50, p34_clean26Test52, p34_clean26Test54, p34_clean26Test56, p34_clean26Test58, p34_clean26Test60, p34_clean26Test62, p34_clean26Test64, p34_clean26Test66, p34_clean26Test68, p34_clean26Test70, p34_clean26Test72, p34_clean26Test74, p34_clean26Test76, p34_clean26Test78, p34_clean26Test80, p34_clean26Test82, p34_clean26Test84, p34_clean26Test86, p34_clean26Test88, p34_clean26Test90, p34_clean26Test92, p34_clean26Test94, p34_clean26Test96, p34_clean26Test98, p34_clean26Test100, p34_clean26Test102, p34_clean26Test104, p34_clean26Test106, p34_clean26Test108, p34_clean26Test110, p34_clean26Test112, p34_clean26Test114, p34_clean26Test116, p34_clean26Test118, p34_clean26Test120, p34_clean26Test122, p34_clean26Test124, p34_clean26Test126, p34_clean26Test128, p34_clean26Test130, p34_clean26Test132, p34_clean26Test134, p34_clean26Test136, p34_clean26Test138, p34_clean26Test140, p34_clean26Test142, p34_clean26Test144, p34_clean26Test146, p34_clean26Test148, p34_clean26Test150, p34_clean26Test152, p34_clean26Test154, p34_clean26Test156, p34_clean26Test158, p34_clean26Test160]

end Erdos151.Order67.Master
