import order67_lean.master.AcrossCheck

/-! Integer prices for H = 33 at 22 ≤ E ≤ 24. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_e22Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,12390793506,0,22623989762,0,0,[],[]⟩
 else ⟨0,0,0,0,57439950640,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,1058151230,12390793506,0,13448944737,0,6348907383,[(10,11101442361)],[]⟩
 else (if j < 57 then ⟨0,0,-24781587012,0,12390793506,0,13448944737,0,0,[(3,9175045026)],[]⟩
 else ⟨-5210922576065,0,0,0,12390793506,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-2053058444,0,-26897889473,414827957,12390793506,0,13448944737,0,2488967739,[(3,1388564382),(9,10976868088)],[]⟩
 else ⟨0,-869900170115,0,0,12390793506,0,22623989762,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-5482651915713,0,0,12390793506,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-887403516024,-2116302461,972408106,12390793506,0,13448944737,0,5834448636,[(9,10944831737)],[]⟩
 else ⟨-24781587012,0,-49563174025,0,12390793506,0,13448944737,0,0,[(8,10082893861)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2237678205221,0,0,0,12390793506,0,0,0,0,[],[]⟩
 else ⟨-24781587012,0,-53795778946,0,12390793506,0,13448944737,0,0,[(2,3167728752),(8,10613650711)],[]⟩)
 else (if j < 117 then ⟨0,-912591767914,-24781587012,0,12390793506,0,13448944737,0,0,[(7,3948770578),(11,5226274448)],[]⟩
 else (if j < 118 then ⟨-2053058444,-4777032691646,0,414827957,12390793506,0,0,0,0,[],[]⟩
 else ⟨-871818591,-915207223688,-29014191934,217954648,12390793506,0,13448944737,2620606719,1307727887,[(8,11855657204)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-863081615281,0,0,12390793506,0,30326519953,0,0,[],[]⟩
 else ⟨0,-2541407544869,0,0,12390793506,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-877062537350,-4232604922,910637579,12390793506,0,13448944737,0,5463825473,[(8,10701123262)],[]⟩
 else (if j < 169 then ⟨-51679476485,0,-76461063498,0,12390793506,0,13448944737,0,0,[(6,10385510139)],[]⟩
 else ⟨-1246596748273,0,0,0,12390793506,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-51679476485,0,-80693668419,0,12390793506,0,17699815407,0,0,[(7,10413510449)],[]⟩
 else ⟨-24781587012,-960435971519,-49563174025,0,12390793506,0,13448944737,0,0,[(6,10777336743)],[]⟩)
 else (if j < 174 then ⟨-1557541806474,-960435971519,0,0,12390793506,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-33246796856,-983715298589,-55912081407,1058151230,12390793506,0,17044358406,0,0,[(7,8633059362)],[]⟩
 else ⟨0,-908329594805,-24781587012,0,12390793506,0,13448944737,0,0,[(7,9843524225)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2205624462057,0,0,12390793506,0,0,0,0,[],[]⟩
 else ⟨-7199644635,-930910998418,-31130494395,1058151230,12390793506,0,14487076275,0,6348907383,[(7,9271239660)],[]⟩)
 else (if j < 181 then ⟨0,-859907161589,0,0,12390793506,0,28911420387,0,0,[(7,9909419958)],[]⟩
 else (if j < 182 then ⟨0,-1582326087921,0,0,12390793506,0,0,0,0,[],[]⟩
 else ⟨0,-870488673894,-6348907383,1058151230,12390793506,0,13448944737,0,6348907383,[(7,9508622200)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-78577365959,0,-103358952971,0,12390793506,0,13831395605,0,0,[(5,8792594157)],[]⟩
 else ⟨-751056019799,0,0,0,12390793506,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-78577365959,0,-107591557893,0,12390793506,0,21909864619,0,0,[(7,7792069013)],[]⟩
 else (if j < 229 then ⟨-51679476485,-1003087726963,-76461063498,0,12390793506,0,13448944737,0,0,[(5,9262786081)],[]⟩
 else ⟨-51679476485,-3216914989388,0,0,12390793506,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-60144686329,-1025170912621,-82809970880,1058151230,12390793506,0,20904545255,0,0,[(6,7013554248)],[]⟩
 else ⟨-26561810840,-964132836483,-51679476485,168039317,12390793506,0,13448944737,0,0,[(5,9618512685)],[]⟩)
 else (if j < 234 then ⟨-25217496308,-1844623882938,0,0,12390793506,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-33682706151,-983715298589,-58028383868,1058151230,12390793506,0,13448944737,155449619257,6348907383,[(6,33666367804)],[]⟩
 else ⟨-435909296,-905515368887,-26897889473,0,12390793506,0,24500919742,0,0,[(6,8502641609)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-435909296,-1368992062948,0,0,12390793506,0,0,0,0,[],[]⟩
 else ⟨-5075299875,-922639616326,-33246796856,713510310,12390793506,0,13448944737,1325750077,4281061860,[(6,9175045026)],[]⟩)
 else (if j < 241 then ⟨0,-856732707898,-2116302461,0,12390793506,0,23518176675,0,0,[(5,10002998315)],[]⟩
 else (if j < 242 then ⟨0,-1118785359447,0,0,12390793506,0,0,0,0,[],[]⟩
 else ⟨0,-869857626102,-8465209844,1026598841,12390793506,0,13448944737,5247719379,6159593045,[(6,9175045026)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-105475255432,0,-130256842444,0,12390793506,0,16220769579,0,0,[(4,6403220183)],[]⟩
 else ⟨-453731582715,0,0,0,12390793506,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-87042575802,-1069644624947,-113940465275,1058151230,12390793506,0,17992625230,0,6348907383,[(4,5403733243)],[]⟩
 else (if j < 288 then ⟨-78577365959,-2354077789387,0,0,12390793506,0,0,0,0,[],[]⟩
 else ⟨-54832196778,-1009233443967,-81730086251,172736305,13276208431,0,14418979300,0,1036417831,[(4,8205010462)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-51700557824,-1456507459698,0,0,12390793506,0,0,0,0,[],[]⟩
 else ⟨-26897889473,-966784878902,-53795778946,0,13448944737,0,13448944737,0,0,[(4,8976860607),(5,198184419)],[]⟩)
 else (if j < 294 then ⟨-26047152221,-1138583876025,0,0,12390793506,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-34315488756,-983715298589,-60144686329,1058151230,12390793506,0,15663588184,39743840483,6348907383,[(10,6960401578)],[]⟩
 else ⟨-2531130417,-917383527739,-29014191934,316391302,12925139456,0,13448944737,0,1898347813,[(3,5865244803),(4,3309800223)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-245513796615,-905515368887,0,0,12390793506,0,0,0,0,[],[]⟩
 else ⟨-8465209844,-930910998418,-35363099317,1058151230,12390793506,0,13448944737,60802827767,6348907383,[(10,9175045026)],[]⟩)
 else (if j < 301 then ⟨0,-857790859129,-4232604922,423260492,12390793506,0,13448944737,0,0,[(2,7812968623),(3,3273032522)],[]⟩
 else (if j < 302 then ⟨0,-853460922362,0,0,12390793506,0,0,0,0,[],[]⟩
 else ⟨0,-870488673894,-10581512304,1058151230,12390793506,0,13448944737,61226289540,6348907383,[(10,9175045026)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨397514117838,0,-298476055236,16735438151,5888551611,12390793506,22623989762,0,0,[],[]⟩
 else ⟨-93637103475,0,0,1058151230,0,12390793506,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨445059456376,-570267838006,-239536008938,13889969211,8734020552,12390793506,13448944737,0,0,[(1,2998945675),(3,6176099351)],[]⟩
 else (if j < 344 then ⟨473394777919,-3276007554260,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else ⟨474115810988,-513831242451,-209410962426,13355623261,9268366502,12390793506,13448944737,0,0,[(3,10089757804)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨498176364931,-1613910297124,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else ⟨503172165600,-457394646896,-179285915914,12821277311,9802712452,12390793506,13448944737,0,0,[(4,9175045026)],[]⟩)
 else (if j < 352 then ⟨522957951943,-1021208449236,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else (if j < 353 then ⟨544095437813,-383157674940,-138419944587,10803566660,11820423102,12390793506,24842541572,0,0,[(4,14585079672)],[]⟩
 else ⟨547739538955,-707948435954,0,1058151230,0,12390793506,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨568877024825,-333133230785,-109545635388,10803566660,10871404352,12390793506,19026422887,0,0,[(4,3597566875)],[]⟩
 else ⟨572521125968,-510079793179,0,1058151230,0,12390793506,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-273496720994,-79818132824,10002561191,12621428571,12390793506,13448944737,0,0,[(2,19050194757),(6,3088645909)],[]⟩
 else (if j < 392 then ⟨0,-369906835659,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else ⟨603049510404,0,-319237898742,12621587593,10002402169,0,57018961299,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨271371213156,0,0,1058151230,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨634756369527,-523151822634,-276138505424,11755928579,10868061183,0,22623989762,0,0,[],[]⟩
 else ⟨720338588318,-2752080907603,0,1058151230,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨529738836636,-508344282403,-230021738603,12621587593,10002402169,7679615487,31006185556,0,0,[],[]⟩
 else (if j < 404 then ⟨473394777919,-1282001591895,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else ⟨483332017586,-493960686447,-199981017447,12097782313,10526207450,12390793506,23979456637,0,0,[(5,5286744901)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨498176364931,-849272074593,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else ⟨515927766863,-432214998894,-167222506275,11121012030,11502977733,12390793506,21905480948,0,0,[(3,12271924981)],[]⟩)
 else (if j < 412 then ⟨522957951943,-603905244310,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else (if j < 413 then ⟨540709353875,-382190554739,-140466297358,11121012030,11502977733,12390793506,19545126726,0,0,[(3,11445100989)],[]⟩
 else ⟨547739538955,-443157874669,0,1058151230,0,12390793506,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨569964744243,-318744700519,-106716022297,10002561191,12621428571,12390793506,13448944737,0,0,[(2,19141087457)],[]⟩
 else ⟨572521125968,-327732432571,0,1058151230,0,12390793506,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-268720256364,-79818132824,10002561191,12621428571,12390793506,13448944737,0,0,[(2,17195120453)],[]⟩
 else (if j < 452 then ⟨0,-238205234783,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else ⟨609128261530,-570004703989,-321386484949,11755928579,10868061183,0,47044236730,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-412782349432,-3635736536877,0,139494754950,0,0,0,0,0,[],[]⟩
 else ⟨660307517770,-441860829431,-251850186792,8456219926,14167769836,0,29150925523,0,0,[],[]⟩)
 else (if j < 460 then ⟨719492067333,-1033498705614,0,1058151230,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨623531485211,-384284601006,-195940696950,6779756300,15772024480,4685583036,20634739099,0,0,[(2,5787390705)],[]⟩
 else ⟨712105856940,-635146230969,0,1058151230,0,2010487338,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨604314756988,-371150138275,-173318879197,7654092604,14969897158,6998309586,14533141718,0,0,[(2,9483523620)],[]⟩
 else ⟨498176364931,-482952963327,0,1058151230,0,12390793506,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨599220766668,-344568794951,-147457407555,7826828909,14797160853,8779165017,13448944737,0,0,[(2,9175045026)],[]⟩
 else (if j < 472 then ⟨522957951943,-379612343854,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else ⟨613002576406,-302802485690,-121595935913,7999565215,14624424548,9294606620,13709639182,0,0,[(2,8914350580)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨547739538955,-293297500479,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else ⟨615920345210,-265896332460,-96814348901,7999565215,14624424548,10387797530,16057361284,0,0,[(2,8712341064)],[]⟩)
 else (if j < 480 then ⟨572521125968,-220341460708,0,1058151230,0,12390793506,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-248819628659,-79366622258,9689472660,12934517102,11316701142,20864202084,0,0,[(2,4355021687)],[]⟩
 else ⟨0,-159429034127,0,1058151230,0,12390793506,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-340618179825,-247620173435,0,0,0,22623989762,0,0,[],[]⟩
 else ⟨84192880998,-2142271282632,0,77267036023,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-290593735670,-222838586423,0,0,0,22623989762,0,0,[],[]⟩
 else (if j < 520 then ⟨513878100257,-872314335611,0,26654081992,0,0,0,0,0,[],[]⟩
 else ⟨0,-240569291515,-198056999410,0,0,0,22623989762,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨751892343205,-321979152958,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-190755288990,-173275412398,0,0,0,22623989762,0,0,[],[]⟩)
 else (if j < 528 then ⟨498176364931,-276114774420,0,0,0,12390793506,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-152179222584,-148493825386,0,0,0,22623989762,0,0,[],[]⟩
 else ⟨495009142644,-210088699611,0,0,0,12390793506,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-111542090447,-123712238374,0,0,0,22623989762,0,0,[],[]⟩
 else ⟨503690922216,-160064255455,0,0,0,12390793506,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-70904958310,-98930651361,0,0,0,22623989762,0,0,[],[]⟩
 else (if j < 540 then ⟨429687372622,-110039811300,0,0,0,12390793506,0,0,0,[],[]⟩
 else ⟨0,-30267826173,-74149064349,0,0,0,22623989762,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-87577143534,0,0,0,12390793506,0,0,0,[],[]⟩
 else ⟨276781769511,-1561965054141,0,53087609836,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-285817271039,-228273610506,0,0,0,22623989762,0,0,[],[]⟩
 else (if j < 580 then ⟨666036593747,-413299292190,0,7528455183,11020178134,0,0,0,0,[],[]⟩
 else ⟨0,-236003268515,-203030753363,0,0,0,22623989762,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨707916874419,-237313463885,0,1585409246,13498561765,1902854615,0,0,0,[],[]⟩
 else ⟨0,-187500832026,-177787896220,0,0,0,22623989762,0,0,[],[]⟩)
 else (if j < 588 then ⟨696279957420,-163219220364,0,0,14395945056,4040861664,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-138998395538,-152545039077,0,0,0,22623989762,0,0,[],[]⟩
 else ⟨709587685879,-125572297473,0,0,14774661678,4614554592,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-97149533446,-127302181934,0,0,0,22623989762,0,0,[],[]⟩
 else ⟨715539071189,-82186317367,0,0,13995546121,5399146330,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-56512401309,-102059324791,0,0,0,22623989762,0,0,[],[]⟩
 else (if j < 600 then ⟨683667570114,-65209507930,0,0,12984135196,7759691667,0,0,0,[],[]⟩
 else ⟨0,-15875269172,-76816467649,0,0,0,22623989762,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-59823042531,0,0,9051108453,10948118721,0,0,0,[],[]⟩
 else ⟨779906801503,-269772174049,0,2413796548,0,0,0,0,0,[],[⟨1,2,122,12299909944⟩]⟩)
 else (if j < 641 then ⟨0,-232748811551,-223035875745,0,0,0,22623989762,0,0,[],[]⟩
 else (if j < 644 then ⟨824884175824,-158488399782,0,0,0,0,0,0,0,[],[⟨1,2,122,12447479098⟩]⟩
 else ⟨0,-184246375062,-197793018602,0,0,0,22623989762,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨804744476384,-158739136726,0,0,0,0,0,0,0,[],[⟨2,1,286,9921196045⟩]⟩
 else ⟨0,-135743938574,-172550161459,0,0,0,22623989762,0,0,[],[]⟩)
 else (if j < 652 then ⟨729391401079,-119054352544,0,0,0,4657426154,0,0,0,[],[⟨2,1,286,7592482968⟩]⟩
 else (if j < 653 then ⟨0,-87241502085,-147307304316,0,0,0,22623989762,0,0,[],[]⟩
 else ⟨744062627615,-75540082837,0,0,0,5017444757,0,0,0,[],[⟨2,1,286,7102511632⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-42119844308,-122064447173,0,0,0,22623989762,0,0,[],[]⟩
 else ⟨679082633705,-23086028885,0,0,0,4772713249,0,0,0,[],[⟨2,1,286,6770301194⟩]⟩)
 else (if j < 661 then ⟨0,-1482712171,-96821590030,0,0,0,22623989762,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-11555656750,0,0,0,7196278501,0,0,0,[],[⟨2,1,286,5248915027⟩]⟩
 else ⟨779132807426,-200151283959,0,0,2800523558,0,0,0,0,[],[⟨1,1,162,17214604838⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨806721642120,-158739136726,0,0,2913863925,0,0,0,0,[],[⟨1,1,162,16928528166⟩]⟩
 else ⟨827961569431,-127217556576,0,0,5570108700,0,0,0,0,[],[⟨1,1,162,15157698316⟩]⟩)
 else (if j < 717 then ⟨787794456559,-83515239688,0,0,426329932,3320876196,0,0,0,[],[⟨1,1,162,16613394878⟩]⟩
 else (if j < 721 then ⟨737355996932,-54798476273,0,0,21585930112,1057080287,0,0,0,[],[]⟩
 else ⟨0,-23759627972,0,0,22619408845,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨760144478662,-231222710881,0,0,0,0,0,0,0,[],[⟨1,2,186,23122271088⟩]⟩
 else (if j < 769 then ⟨767486394298,-212992043310,0,0,0,0,0,0,0,[],[⟨1,2,186,25302230010⟩]⟩
 else ⟨762761486781,-209844904680,0,0,0,0,0,0,0,[],[⟨1,2,186,28990541826⟩]⟩))
 else (if j < 777 then ⟨756476978427,-190657737070,0,0,0,0,0,0,0,[],[⟨1,2,186,31074850745⟩]⟩
 else (if j < 781 then ⟨442630330421,-42115202307,0,0,0,0,0,0,0,[],[⟨1,2,186,21057601154⟩]⟩
 else ⟨0,-98859933875,0,0,0,0,0,0,0,[],[⟨1,2,186,27623025140⟩]⟩))))))))

def p33_e22 : Book := ⟨33,true,false,6292353625028,-7582073484497,788687019883,6348907383,274331763369,38549535869274,12390793506,1058151230,⟨181,18,13,1,0,3,0,0⟩,p33_e22Rates⟩
def p33_e22Root : AcrossRates := ⟨8000000000,5282393490,190166165623,-105647869791,-36823934895,214722819278,6,24⟩

theorem p33_e22_upper : weightedUpper p33_e22 = -29906986035 := by decide +kernel

theorem p33_e22_private : PrivOK p33_e22 := by
  have a : groups.all (fun p => (p33_e22.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_e22Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_e22Test0 : p33_e22Keys0.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_e22Test2 : p33_e22Keys2.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_e22Test4 : p33_e22Keys4.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_e22Test6 : p33_e22Keys6.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_e22Test8 : p33_e22Keys8.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_e22Test10 : p33_e22Keys10.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_e22Test12 : p33_e22Keys12.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_e22Test14 : p33_e22Keys14.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_e22Test16 : p33_e22Keys16.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_e22Test18 : p33_e22Keys18.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_e22Test20 : p33_e22Keys20.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_e22Test22 : p33_e22Keys22.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_e22Test24 : p33_e22Keys24.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_e22Test26 : p33_e22Keys26.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_e22Test28 : p33_e22Keys28.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_e22Test30 : p33_e22Keys30.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_e22Test32 : p33_e22Keys32.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_e22Test34 : p33_e22Keys34.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_e22Test36 : p33_e22Keys36.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_e22Test38 : p33_e22Keys38.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_e22Test40 : p33_e22Keys40.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_e22Test42 : p33_e22Keys42.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_e22Test44 : p33_e22Keys44.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_e22Test46 : p33_e22Keys46.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_e22Test48 : p33_e22Keys48.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_e22Test50 : p33_e22Keys50.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_e22Test52 : p33_e22Keys52.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_e22Test54 : p33_e22Keys54.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_e22Test56 : p33_e22Keys56.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_e22Test58 : p33_e22Keys58.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_e22Test60 : p33_e22Keys60.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_e22Test62 : p33_e22Keys62.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_e22Test64 : p33_e22Keys64.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_e22Test66 : p33_e22Keys66.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_e22Test68 : p33_e22Keys68.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_e22Test70 : p33_e22Keys70.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_e22Test72 : p33_e22Keys72.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_e22Test74 : p33_e22Keys74.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_e22Test76 : p33_e22Keys76.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_e22Test78 : p33_e22Keys78.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_e22Test80 : p33_e22Keys80.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_e22Test82 : p33_e22Keys82.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_e22Test84 : p33_e22Keys84.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_e22Test86 : p33_e22Keys86.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_e22Test88 : p33_e22Keys88.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_e22Test90 : p33_e22Keys90.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_e22Test92 : p33_e22Keys92.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_e22Test94 : p33_e22Keys94.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_e22Test96 : p33_e22Keys96.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_e22Test98 : p33_e22Keys98.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_e22Test100 : p33_e22Keys100.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_e22Test102 : p33_e22Keys102.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_e22Test104 : p33_e22Keys104.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_e22Test106 : p33_e22Keys106.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_e22Test108 : p33_e22Keys108.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_e22Test110 : p33_e22Keys110.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_e22Test112 : p33_e22Keys112.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_e22Test114 : p33_e22Keys114.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_e22Test116 : p33_e22Keys116.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_e22Test118 : p33_e22Keys118.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_e22Test120 : p33_e22Keys120.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_e22Test122 : p33_e22Keys122.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_e22Test124 : p33_e22Keys124.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_e22Test126 : p33_e22Keys126.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_e22Test128 : p33_e22Keys128.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_e22Test130 : p33_e22Keys130.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_e22Test132 : p33_e22Keys132.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_e22Test134 : p33_e22Keys134.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_e22Test136 : p33_e22Keys136.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_e22Test138 : p33_e22Keys138.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_e22Test140 : p33_e22Keys140.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_e22Test142 : p33_e22Keys142.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_e22Test144 : p33_e22Keys144.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_e22Test146 : p33_e22Keys146.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_e22Test148 : p33_e22Keys148.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_e22Test150 : p33_e22Keys150.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_e22Test152 : p33_e22Keys152.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_e22Test154 : p33_e22Keys154.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_e22Test156 : p33_e22Keys156.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_e22Test158 : p33_e22Keys158.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel
private def p33_e22Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_e22Test160 : p33_e22Keys160.all (acrossTest p33_e22 p33_e22Root) = true := by decide +kernel

theorem p33_e22_checked : AcrossChecked p33_e22 p33_e22Root := by
  apply across_of_test
  rw [show groups = p33_e22Keys0 ++ p33_e22Keys2 ++ p33_e22Keys4 ++ p33_e22Keys6 ++ p33_e22Keys8 ++ p33_e22Keys10 ++ p33_e22Keys12 ++ p33_e22Keys14 ++ p33_e22Keys16 ++ p33_e22Keys18 ++ p33_e22Keys20 ++ p33_e22Keys22 ++ p33_e22Keys24 ++ p33_e22Keys26 ++ p33_e22Keys28 ++ p33_e22Keys30 ++ p33_e22Keys32 ++ p33_e22Keys34 ++ p33_e22Keys36 ++ p33_e22Keys38 ++ p33_e22Keys40 ++ p33_e22Keys42 ++ p33_e22Keys44 ++ p33_e22Keys46 ++ p33_e22Keys48 ++ p33_e22Keys50 ++ p33_e22Keys52 ++ p33_e22Keys54 ++ p33_e22Keys56 ++ p33_e22Keys58 ++ p33_e22Keys60 ++ p33_e22Keys62 ++ p33_e22Keys64 ++ p33_e22Keys66 ++ p33_e22Keys68 ++ p33_e22Keys70 ++ p33_e22Keys72 ++ p33_e22Keys74 ++ p33_e22Keys76 ++ p33_e22Keys78 ++ p33_e22Keys80 ++ p33_e22Keys82 ++ p33_e22Keys84 ++ p33_e22Keys86 ++ p33_e22Keys88 ++ p33_e22Keys90 ++ p33_e22Keys92 ++ p33_e22Keys94 ++ p33_e22Keys96 ++ p33_e22Keys98 ++ p33_e22Keys100 ++ p33_e22Keys102 ++ p33_e22Keys104 ++ p33_e22Keys106 ++ p33_e22Keys108 ++ p33_e22Keys110 ++ p33_e22Keys112 ++ p33_e22Keys114 ++ p33_e22Keys116 ++ p33_e22Keys118 ++ p33_e22Keys120 ++ p33_e22Keys122 ++ p33_e22Keys124 ++ p33_e22Keys126 ++ p33_e22Keys128 ++ p33_e22Keys130 ++ p33_e22Keys132 ++ p33_e22Keys134 ++ p33_e22Keys136 ++ p33_e22Keys138 ++ p33_e22Keys140 ++ p33_e22Keys142 ++ p33_e22Keys144 ++ p33_e22Keys146 ++ p33_e22Keys148 ++ p33_e22Keys150 ++ p33_e22Keys152 ++ p33_e22Keys154 ++ p33_e22Keys156 ++ p33_e22Keys158 ++ p33_e22Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_e22Test0, p33_e22Test2, p33_e22Test4, p33_e22Test6, p33_e22Test8, p33_e22Test10, p33_e22Test12, p33_e22Test14, p33_e22Test16, p33_e22Test18, p33_e22Test20, p33_e22Test22, p33_e22Test24, p33_e22Test26, p33_e22Test28, p33_e22Test30, p33_e22Test32, p33_e22Test34, p33_e22Test36, p33_e22Test38, p33_e22Test40, p33_e22Test42, p33_e22Test44, p33_e22Test46, p33_e22Test48, p33_e22Test50, p33_e22Test52, p33_e22Test54, p33_e22Test56, p33_e22Test58, p33_e22Test60, p33_e22Test62, p33_e22Test64, p33_e22Test66, p33_e22Test68, p33_e22Test70, p33_e22Test72, p33_e22Test74, p33_e22Test76, p33_e22Test78, p33_e22Test80, p33_e22Test82, p33_e22Test84, p33_e22Test86, p33_e22Test88, p33_e22Test90, p33_e22Test92, p33_e22Test94, p33_e22Test96, p33_e22Test98, p33_e22Test100, p33_e22Test102, p33_e22Test104, p33_e22Test106, p33_e22Test108, p33_e22Test110, p33_e22Test112, p33_e22Test114, p33_e22Test116, p33_e22Test118, p33_e22Test120, p33_e22Test122, p33_e22Test124, p33_e22Test126, p33_e22Test128, p33_e22Test130, p33_e22Test132, p33_e22Test134, p33_e22Test136, p33_e22Test138, p33_e22Test140, p33_e22Test142, p33_e22Test144, p33_e22Test146, p33_e22Test148, p33_e22Test150, p33_e22Test152, p33_e22Test154, p33_e22Test156, p33_e22Test158, p33_e22Test160]

end Erdos151.Order67.Master
