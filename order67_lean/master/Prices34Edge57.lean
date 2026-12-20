import order67_lean.master.ThinCheck

/-! Integer prices for 34 highs at active order 28 or 29 and total order plus debt 57. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p34_edge57Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,6619241190,0,27634440243,0,0,[],[]⟩
 else ⟨0,0,0,0,95132571251,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,6619241190,0,7007197110,56514790986,0,[(10,20627243133)],[]⟩
 else (if j < 57 then ⟨0,0,-13238482381,0,6619241190,0,15707129264,0,0,[(8,11927310979)],[]⟩
 else ⟨-10901191656461,0,0,0,6619241190,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-13238482381,0,6619241190,0,6619241190,81409549231,0,[(9,21015199052)],[]⟩
 else ⟨0,-1317724849149,0,0,6619241190,0,27634440243,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-11086889852955,0,0,6619241190,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-1317724849149,0,0,6619241190,0,6619241190,39379151126,0,[(9,21015199052)],[]⟩
 else ⟨-13238482381,0,-26476964761,0,6619241190,0,18736425288,0,0,[(6,8898014955)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-4882285212364,0,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨-13238482381,0,-26476964761,0,6619241190,0,19422334726,0,0,[(8,8212105517)],[]⟩)
 else (if j < 117 then ⟨0,-1422030527551,-13238482381,0,6619241190,0,14003227695,0,0,[(7,13631212548)],[]⟩
 else (if j < 118 then ⟨0,-10010268621222,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨0,-1422030527551,-13238482381,0,6619241190,0,11953043572,17723931124,0,[(8,15681396671)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-1308063775411,0,0,6619241190,0,27634440243,0,0,[],[]⟩
 else ⟨0,-5127983408858,0,0,6619241190,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-1308063775411,0,0,6619241190,0,6619241190,18363952073,0,[(8,21015199052)],[]⟩
 else (if j < 169 then ⟨-26476964761,0,-39715447142,0,6619241190,0,26214728790,0,0,[(8,1419711453)],[]⟩
 else ⟨-2875983064331,0,0,0,6619241190,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-26476964761,0,-39715447142,0,6619241190,0,29771024216,0,0,[(7,3380920862)],[]⟩
 else ⟨-13238482381,-1545952233758,-26476964761,0,6619241190,0,18736425288,0,0,[(6,8898014955)],[]⟩)
 else (if j < 174 then ⟨-3693847577865,-1545952233758,0,0,6619241190,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-13238482381,-1545952233758,-26476964761,0,6619241190,0,18338596582,0,0,[(7,9295843661)],[]⟩
 else ⟨0,-1422030527551,-13238482381,0,6619241190,0,11731358937,0,0,[(6,15903081305)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-4619672792992,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨0,-1422030527551,-13238482381,0,6619241190,0,10093671861,15058136434,0,[(7,17540768382)],[]⟩)
 else (if j < 181 then ⟨0,-1298402701673,0,0,6619241190,0,27634440243,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-3181681260826,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨0,-1298402701673,0,0,6619241190,0,6619241190,0,0,[(7,20801026168),(10,214172885)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-39715447142,0,-83626636005,0,6619241190,0,27634440243,0,0,[],[]⟩
 else ⟨-1872831990315,0,0,0,6619241190,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-39715447142,0,-52953929523,0,6619241190,0,45709079589,18363952073,0,[],[]⟩
 else (if j < 229 then ⟨-26476964761,-1626363390673,-39715447142,0,6619241190,0,25741491639,0,0,[(6,1892948604)],[]⟩
 else ⟨-26476964761,-7777595263472,0,0,6619241190,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-26476964761,-1626363390673,-39715447142,0,6619241190,0,29691934577,0,0,[(6,3944407672)],[]⟩
 else ⟨-13238482381,-1545952233758,-26476964761,0,6619241190,0,16956822297,0,0,[(5,10677617946)],[]⟩)
 else (if j < 234 then ⟨-13238482381,-4098123694744,0,0,6619241190,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-13238482381,-1545952233758,-26476964761,0,6619241190,0,16251640541,2599954075,0,[(6,11382799702)],[]⟩
 else ⟨0,-1422030527551,-13238482381,0,6619241190,0,11731358937,0,0,[(6,15903081305)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-2862807516915,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨0,-1422030527551,-13238482381,0,6619241190,0,8834125055,5074648887,0,[(6,18800315188)],[]⟩)
 else (if j < 241 then ⟨0,-1323185403390,0,0,6619241190,0,27634440243,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-2238530186810,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨0,-1298108821344,0,0,6619241190,0,6619241190,0,0,[(6,21015199052)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-52953929523,0,-138895516490,0,6619241190,0,27634440243,0,0,[],[]⟩
 else ⟨-1270941345906,0,0,0,6619241190,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-39715447142,-1751823826776,-83626636005,0,6619241190,0,27634440243,0,0,[],[]⟩
 else (if j < 288 then ⟨-39715447142,-6621543137455,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨-26476964761,-1629681395358,-39715447142,0,6619241190,0,16276748620,0,0,[(1,11357691623)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-26476964761,-3563336114116,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨-13238482381,-1545952233758,-26476964761,0,6619241190,0,6619241190,0,0,[(2,9657507430),(3,11357691623)],[]⟩)
 else (if j < 294 then ⟨-13238482381,-2535108118083,0,0,6619241190,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-13238482381,-1545952233758,-26476964761,0,6619241190,0,12344640026,87201158029,0,[(10,15289800217)],[]⟩
 else ⟨0,-1422030527551,-13238482381,0,6619241190,0,6619241190,0,0,[(4,9657507430),(5,11357691623)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-2014374878876,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨0,-1422030527551,-13238482381,0,6619241190,0,6619241190,102424748283,0,[(10,21015199052)],[]⟩)
 else (if j < 301 then ⟨0,-1303534642064,0,0,6619241190,0,6619241190,0,0,[(5,24402538582)],[]⟩
 else (if j < 302 then ⟨0,-1696639542400,0,0,6619241190,0,0,0,0,[],[]⟩
 else ⟨0,-1303534642064,0,0,6619241190,0,6619241190,75830543205,0,[(10,21015199052)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨408306661992,0,-444143391444,22890963641,3861843852,6619241190,27634440243,0,0,[],[]⟩
 else ⟨96724910307,0,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨419194123706,-1616273015867,-393576552292,23184841224,4449599019,6619241190,27634440243,0,0,[],[]⟩
 else (if j < 344 then ⟨1105909131059,-6207717483078,0,0,0,6619241190,0,0,0,[],[]⟩
 else ⟨520051217417,-1234578552476,-270814805748,12232514808,11971073807,6619241190,6619241190,0,0,[(3,17661614725),(8,3353584327)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨1119147613440,-2849202761306,0,0,0,6619241190,0,0,0,[],[]⟩
 else ⟨594772429430,-996810035214,-187064757147,4547173604,23087266639,6619241190,36756781098,0,0,[(4,26350365187)],[]⟩)
 else (if j < 352 then ⟨1132386095820,-1678038475439,0,0,0,6619241190,0,0,0,[],[]⟩
 else (if j < 353 then ⟨617533371236,-873358029539,-155581354665,3356866175,19916343729,6619241190,18871855321,0,0,[(4,33199656107)],[]⟩
 else ⟨1145624578201,-1078670815005,0,0,0,6619241190,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨630771853616,-792737709886,-142342872284,3356866175,19916343729,6619241190,12681300010,0,0,[(4,35875572415)],[]⟩
 else ⟨1158863060582,-713754825792,0,0,0,6619241190,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-680709052805,-110971921176,0,25871174743,6619241190,16752452891,0,0,[(4,35463913981)],[]⟩
 else (if j < 392 then ⟨0,-466064672190,0,0,0,6619241190,0,0,0,[],[]⟩
 else ⟨502543385767,0,-522754542468,22695045252,3470007074,0,147331700974,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨373559391165,0,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨504026764814,-1766174645882,-490995868650,24164433168,3470007074,0,83274622390,0,0,[],[]⟩
 else ⟨1056777158713,-5409741904104,0,9332151550,0,6619241190,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨482554439302,-1433744863026,-314376157796,15264801774,12369638468,6619241190,58087124207,0,0,[(3,8285614500)],[]⟩
 else (if j < 404 then ⟨1087174744241,-2494241096036,0,6472301026,0,6619241190,0,0,0,[],[]⟩
 else ⟨556166563771,-1154667733728,-225670622805,7718096513,19916343729,6619241190,37782809020,0,0,[(3,21123687548)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨1119147613440,-1478710368036,0,1788704321,0,6619241190,0,0,0,[],[]⟩
 else ⟨612341652924,-956402820362,-169495533652,2351020667,25283419576,6619241190,27065870028,0,0,[(3,29635822968)],[]⟩)
 else (if j < 412 then ⟨1132386095820,-939178856580,0,0,0,6619241190,0,0,0,[],[]⟩
 else (if j < 413 then ⟨636353387338,-850706071530,-141466342588,1004364163,24621347755,6619241190,12143581337,0,0,[(3,34542863596)],[]⟩
 else ⟨1145624578201,-619456652004,0,0,0,6619241190,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨655275762352,-762835646887,-125385913891,293877583,26752807493,6619241190,11305205295,0,0,[(3,30728146884)],[]⟩
 else ⟨1158863060582,-401895688160,0,0,0,6619241190,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-685308445951,-112931105065,489795972,26165052326,6619241190,15820854477,0,0,[(3,29934780066)],[]⟩
 else (if j < 452 then ⟨0,-242712576163,0,0,0,6619241190,0,0,0,[],[]⟩
 else ⟨540168753859,-1744424654953,-449854826951,17991874240,7291545336,0,124106498730,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-1075205294002,-7430546798536,0,287413630223,0,0,0,0,0,[],[]⟩
 else ⟨631366262779,-1391708945937,-287051489325,8246995923,19387444320,0,77683556581,0,0,[],[]⟩)
 else (if j < 460 then ⟨1215638947281,-2048868152801,0,2712910360,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨657466194933,-1094771918918,-177164333080,0,27634440243,3319657351,50499189925,0,0,[(3,2714109727)],[]⟩
 else ⟨1228877429662,-1195152015512,0,2712910360,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨617911335877,-1017343155733,-163925850699,0,27634440243,6619241190,19818452913,0,0,[(2,23438535399)],[]⟩
 else ⟨1119147613440,-815415001955,0,1788704321,0,6619241190,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨629910876418,-915995605509,-151926310158,154867730,27479572513,6619241190,10719030076,0,0,[(2,24265707275)],[]⟩
 else (if j < 472 then ⟨1132386095820,-545563319477,0,0,0,6619241190,0,0,0,[],[]⟩
 else ⟨644388300639,-833207137636,-137448885938,0,27634440243,6619241190,6619241190,0,0,[(2,23607633357)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨1145624578201,-363313876670,0,0,0,6619241190,0,0,0,[],[]⟩
 else ⟨657626783019,-764699774769,-124210403557,0,27634440243,6619241190,7176041002,0,0,[(2,20458399241)],[]⟩)
 else (if j < 480 then ⟨-75580695483,-45647196128,0,0,0,6619241190,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-697172003848,-110971921176,0,27634440243,6619241190,18002943355,0,0,[(2,17309165125)],[]⟩
 else ⟨0,-112698504143,0,0,0,6619241190,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-1320172467137,-263118517413,0,0,0,27634440243,0,0,[],[]⟩
 else ⟨-135133716239,-4617884859196,0,169904683002,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-1201333837736,-211376167928,0,0,0,27634440243,0,0,[],[]⟩
 else (if j < 520 then ⟨1215638947281,-1041815384747,0,2712910360,0,0,0,0,0,[],[]⟩
 else ⟨0,-1082495208336,-177164333080,0,0,0,27634440243,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨1228877429662,-668291473794,0,2712910360,0,0,0,0,0,[],[]⟩
 else ⟨0,-965463226709,-163925850699,0,0,0,27634440243,0,0,[],[]⟩)
 else (if j < 528 then ⟨1119147613440,-445241104523,0,0,0,6619241190,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-876224415572,-150687368318,0,0,0,27634440243,0,0,[],[]⟩
 else ⟨1132386095820,-300319237720,0,0,0,6619241190,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-782796651407,-137448885938,0,0,0,27634440243,0,0,[],[]⟩
 else ⟨1145624578201,-180354751431,0,0,0,6619241190,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-714289288541,-124210403557,0,0,0,27634440243,0,0,[],[]⟩
 else (if j < 540 then ⟨827466500646,-45647196128,0,0,0,6619241190,0,0,0,[],[]⟩
 else ⟨0,-660000000000,-110971921176,0,0,0,27634440243,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-11576448127,0,0,0,6619241190,0,0,0,[],[]⟩
 else ⟨-391057475540,-5393208931046,0,201895152915,21836474651,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-1208886631683,-211376167928,0,0,0,27634440243,0,0,[],[]⟩
 else (if j < 580 then ⟨1193949331430,-428886631683,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-1090048002283,-177164333080,0,0,0,27634440243,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨1245154891822,-344824938503,0,0,15777784912,0,0,0,0,[],[]⟩
 else ⟨0,-971209372882,-163925850699,0,0,0,27634440243,0,0,[],[]⟩)
 else (if j < 588 then ⟨1119147613440,-335330073866,0,1788704321,30197062086,6619241190,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-873751524222,-150687368318,0,0,0,27634440243,0,0,[],[]⟩
 else ⟨1132386095820,-206902819458,0,0,22100215494,6619241190,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-799558169027,-137448885938,0,0,0,27634440243,0,0,[],[]⟩
 else ⟨1200382898734,-108599535319,0,0,21980754233,4239066028,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-731050806160,-124210403557,0,0,0,27634440243,0,0,[],[]⟩
 else (if j < 600 then ⟨1096133922067,-83012750346,0,0,28173920095,6619241190,0,0,0,[],[]⟩
 else ⟨0,-690000000000,-110971921176,0,0,0,27634440243,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-5957869796,0,0,19612038491,6190494472,0,0,0,[],[]⟩
 else ⟨1254736414362,-752853675857,0,12019874820,16506731295,0,0,0,0,[],[⟨1,2,122,18925530460⟩]⟩)
 else (if j < 641 then ⟨0,-1097600796230,-177164333080,0,0,0,27634440243,0,0,[],[]⟩
 else (if j < 644 then ⟨1383123153188,-384968554148,0,2712910360,0,0,0,0,0,[],[⟨1,2,122,22765069547⟩,⟨1,1,136,5885102081⟩]⟩
 else ⟨0,-978762166829,-163925850699,0,0,0,27634440243,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨1308214727055,-265713881881,0,0,0,0,0,0,0,[],[⟨2,1,286,16607117618⟩]⟩
 else ⟨0,-884827049512,-150687368318,0,0,0,27634440243,0,0,[],[]⟩)
 else (if j < 652 then ⟨1217890547081,-199285411411,0,0,0,4830536869,0,0,0,[],[⟨2,1,286,14191849183⟩]⟩
 else (if j < 653 then ⟨0,-816319686646,-137448885938,0,0,0,27634440243,0,0,[],[]⟩
 else ⟨1310663162412,-125910897061,0,0,0,1215528421,0,0,0,[],[⟨2,1,286,16603170516⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-747812323780,-124210403557,0,0,0,27634440243,0,0,[],[]⟩
 else ⟨1179841710506,-79914518304,0,0,0,2642117243,0,0,0,[],[⟨3,1,432,1898547167⟩,⟨2,1,286,14945989328⟩]⟩)
 else (if j < 661 then ⟨0,-720000000000,-110971921176,0,0,0,27634440243,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-75483527397,0,0,5922160798,4940357929,0,0,0,[],[⟨2,1,286,15584163932⟩]⟩
 else ⟨1332175990406,-402055784573,0,0,0,0,0,0,0,[],[⟨1,2,156,3304970835⟩,⟨1,1,162,36900607622⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨1345414472787,-321644627659,0,0,0,0,0,0,0,[],[⟨1,2,156,3304970835⟩,⟨1,1,162,36900607622⟩]⟩
 else ⟨1351003567300,-251058372396,0,0,0,0,0,0,0,[],[⟨1,1,162,39685855358⟩]⟩)
 else (if j < 717 then ⟨1241589231120,-221367054525,0,0,46260052527,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨1041332437483,-172990208443,0,1757921941,45461698218,0,0,0,0,[],[]⟩
 else ⟨0,-121383583240,0,0,33149601465,0,0,0,0,[],[⟨1,1,162,12706249779⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-434289592547,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨1265217627762,-475214064148,0,1659002343,0,0,0,0,0,[],[⟨1,2,186,51912716952⟩]⟩
 else ⟨1240269576528,-499815874674,0,6432319045,0,0,0,0,0,[],[⟨1,2,186,51912716952⟩]⟩))
 else (if j < 777 then ⟨1199737676525,-507743027393,0,6284742775,0,0,0,0,0,[],[⟨1,2,186,61071215709⟩]⟩
 else (if j < 781 then ⟨1249446650675,-382011471610,0,1725931304,0,0,0,0,0,[],[⟨1,2,186,61071215709⟩]⟩
 else ⟨0,-352120290244,0,3776396974,0,0,0,0,0,[],[⟨1,2,186,59419314700⟩]⟩))))))))

def p34_edge57 : Book := ⟨34,true,false,10752951803981,-12938029690077,821119026541,12308754409,831382966054,49803681074044,6619241190,0,⟨143,22,12,1,0,0,0,0⟩,p34_edge57Rates⟩
def p34_edge57Root : AcrossRates := ⟨0,2756145326,99221231733,57945044577,-22049162607,77172069126,5,24⟩

theorem p34_edge57_upper : weightedUpper p34_edge57 = -72262602034 := by decide +kernel

theorem p34_edge57_private : PrivOK p34_edge57 := by
  have a : groups.all (fun p => (p34_edge57.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_edge57Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_edge57Test0 : p34_edge57Keys0.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_edge57Test2 : p34_edge57Keys2.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_edge57Test4 : p34_edge57Keys4.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_edge57Test6 : p34_edge57Keys6.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_edge57Test8 : p34_edge57Keys8.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_edge57Test10 : p34_edge57Keys10.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_edge57Test12 : p34_edge57Keys12.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_edge57Test14 : p34_edge57Keys14.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_edge57Test16 : p34_edge57Keys16.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_edge57Test18 : p34_edge57Keys18.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_edge57Test20 : p34_edge57Keys20.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_edge57Test22 : p34_edge57Keys22.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_edge57Test24 : p34_edge57Keys24.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_edge57Test26 : p34_edge57Keys26.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_edge57Test28 : p34_edge57Keys28.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_edge57Test30 : p34_edge57Keys30.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_edge57Test32 : p34_edge57Keys32.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_edge57Test34 : p34_edge57Keys34.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_edge57Test36 : p34_edge57Keys36.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_edge57Test38 : p34_edge57Keys38.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_edge57Test40 : p34_edge57Keys40.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_edge57Test42 : p34_edge57Keys42.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_edge57Test44 : p34_edge57Keys44.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_edge57Test46 : p34_edge57Keys46.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_edge57Test48 : p34_edge57Keys48.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_edge57Test50 : p34_edge57Keys50.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_edge57Test52 : p34_edge57Keys52.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_edge57Test54 : p34_edge57Keys54.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_edge57Test56 : p34_edge57Keys56.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_edge57Test58 : p34_edge57Keys58.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_edge57Test60 : p34_edge57Keys60.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_edge57Test62 : p34_edge57Keys62.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_edge57Test64 : p34_edge57Keys64.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_edge57Test66 : p34_edge57Keys66.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_edge57Test68 : p34_edge57Keys68.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_edge57Test70 : p34_edge57Keys70.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_edge57Test72 : p34_edge57Keys72.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_edge57Test74 : p34_edge57Keys74.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_edge57Test76 : p34_edge57Keys76.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_edge57Test78 : p34_edge57Keys78.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_edge57Test80 : p34_edge57Keys80.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_edge57Test82 : p34_edge57Keys82.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_edge57Test84 : p34_edge57Keys84.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_edge57Test86 : p34_edge57Keys86.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_edge57Test88 : p34_edge57Keys88.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_edge57Test90 : p34_edge57Keys90.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_edge57Test92 : p34_edge57Keys92.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_edge57Test94 : p34_edge57Keys94.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_edge57Test96 : p34_edge57Keys96.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_edge57Test98 : p34_edge57Keys98.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_edge57Test100 : p34_edge57Keys100.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_edge57Test102 : p34_edge57Keys102.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_edge57Test104 : p34_edge57Keys104.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_edge57Test106 : p34_edge57Keys106.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_edge57Test108 : p34_edge57Keys108.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_edge57Test110 : p34_edge57Keys110.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_edge57Test112 : p34_edge57Keys112.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_edge57Test114 : p34_edge57Keys114.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_edge57Test116 : p34_edge57Keys116.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_edge57Test118 : p34_edge57Keys118.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_edge57Test120 : p34_edge57Keys120.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_edge57Test122 : p34_edge57Keys122.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_edge57Test124 : p34_edge57Keys124.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_edge57Test126 : p34_edge57Keys126.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_edge57Test128 : p34_edge57Keys128.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_edge57Test130 : p34_edge57Keys130.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_edge57Test132 : p34_edge57Keys132.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_edge57Test134 : p34_edge57Keys134.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_edge57Test136 : p34_edge57Keys136.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_edge57Test138 : p34_edge57Keys138.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_edge57Test140 : p34_edge57Keys140.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_edge57Test142 : p34_edge57Keys142.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_edge57Test144 : p34_edge57Keys144.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_edge57Test146 : p34_edge57Keys146.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_edge57Test148 : p34_edge57Keys148.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_edge57Test150 : p34_edge57Keys150.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_edge57Test152 : p34_edge57Keys152.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_edge57Test154 : p34_edge57Keys154.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_edge57Test156 : p34_edge57Keys156.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_edge57Test158 : p34_edge57Keys158.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel
private def p34_edge57Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_edge57Test160 : p34_edge57Keys160.all (thinTest p34_edge57 p34_edge57Root 15000000000) = true := by decide +kernel

theorem p34_edge57_checked : ThinChecked p34_edge57 p34_edge57Root 15000000000 := by
  apply thin_of_test
  rw [show groups = p34_edge57Keys0 ++ p34_edge57Keys2 ++ p34_edge57Keys4 ++ p34_edge57Keys6 ++ p34_edge57Keys8 ++ p34_edge57Keys10 ++ p34_edge57Keys12 ++ p34_edge57Keys14 ++ p34_edge57Keys16 ++ p34_edge57Keys18 ++ p34_edge57Keys20 ++ p34_edge57Keys22 ++ p34_edge57Keys24 ++ p34_edge57Keys26 ++ p34_edge57Keys28 ++ p34_edge57Keys30 ++ p34_edge57Keys32 ++ p34_edge57Keys34 ++ p34_edge57Keys36 ++ p34_edge57Keys38 ++ p34_edge57Keys40 ++ p34_edge57Keys42 ++ p34_edge57Keys44 ++ p34_edge57Keys46 ++ p34_edge57Keys48 ++ p34_edge57Keys50 ++ p34_edge57Keys52 ++ p34_edge57Keys54 ++ p34_edge57Keys56 ++ p34_edge57Keys58 ++ p34_edge57Keys60 ++ p34_edge57Keys62 ++ p34_edge57Keys64 ++ p34_edge57Keys66 ++ p34_edge57Keys68 ++ p34_edge57Keys70 ++ p34_edge57Keys72 ++ p34_edge57Keys74 ++ p34_edge57Keys76 ++ p34_edge57Keys78 ++ p34_edge57Keys80 ++ p34_edge57Keys82 ++ p34_edge57Keys84 ++ p34_edge57Keys86 ++ p34_edge57Keys88 ++ p34_edge57Keys90 ++ p34_edge57Keys92 ++ p34_edge57Keys94 ++ p34_edge57Keys96 ++ p34_edge57Keys98 ++ p34_edge57Keys100 ++ p34_edge57Keys102 ++ p34_edge57Keys104 ++ p34_edge57Keys106 ++ p34_edge57Keys108 ++ p34_edge57Keys110 ++ p34_edge57Keys112 ++ p34_edge57Keys114 ++ p34_edge57Keys116 ++ p34_edge57Keys118 ++ p34_edge57Keys120 ++ p34_edge57Keys122 ++ p34_edge57Keys124 ++ p34_edge57Keys126 ++ p34_edge57Keys128 ++ p34_edge57Keys130 ++ p34_edge57Keys132 ++ p34_edge57Keys134 ++ p34_edge57Keys136 ++ p34_edge57Keys138 ++ p34_edge57Keys140 ++ p34_edge57Keys142 ++ p34_edge57Keys144 ++ p34_edge57Keys146 ++ p34_edge57Keys148 ++ p34_edge57Keys150 ++ p34_edge57Keys152 ++ p34_edge57Keys154 ++ p34_edge57Keys156 ++ p34_edge57Keys158 ++ p34_edge57Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_edge57Test0, p34_edge57Test2, p34_edge57Test4, p34_edge57Test6, p34_edge57Test8, p34_edge57Test10, p34_edge57Test12, p34_edge57Test14, p34_edge57Test16, p34_edge57Test18, p34_edge57Test20, p34_edge57Test22, p34_edge57Test24, p34_edge57Test26, p34_edge57Test28, p34_edge57Test30, p34_edge57Test32, p34_edge57Test34, p34_edge57Test36, p34_edge57Test38, p34_edge57Test40, p34_edge57Test42, p34_edge57Test44, p34_edge57Test46, p34_edge57Test48, p34_edge57Test50, p34_edge57Test52, p34_edge57Test54, p34_edge57Test56, p34_edge57Test58, p34_edge57Test60, p34_edge57Test62, p34_edge57Test64, p34_edge57Test66, p34_edge57Test68, p34_edge57Test70, p34_edge57Test72, p34_edge57Test74, p34_edge57Test76, p34_edge57Test78, p34_edge57Test80, p34_edge57Test82, p34_edge57Test84, p34_edge57Test86, p34_edge57Test88, p34_edge57Test90, p34_edge57Test92, p34_edge57Test94, p34_edge57Test96, p34_edge57Test98, p34_edge57Test100, p34_edge57Test102, p34_edge57Test104, p34_edge57Test106, p34_edge57Test108, p34_edge57Test110, p34_edge57Test112, p34_edge57Test114, p34_edge57Test116, p34_edge57Test118, p34_edge57Test120, p34_edge57Test122, p34_edge57Test124, p34_edge57Test126, p34_edge57Test128, p34_edge57Test130, p34_edge57Test132, p34_edge57Test134, p34_edge57Test136, p34_edge57Test138, p34_edge57Test140, p34_edge57Test142, p34_edge57Test144, p34_edge57Test146, p34_edge57Test148, p34_edge57Test150, p34_edge57Test152, p34_edge57Test154, p34_edge57Test156, p34_edge57Test158, p34_edge57Test160]

end Erdos151.Order67.Master
