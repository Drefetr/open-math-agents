import order67_lean.master.SevenWidth37

/-! Integer prices for H = 37 at 30 ≤ E ≤ 30. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p37_e30T29W1350Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,140000000000,0,707987389110,0,0,[(11,72726156091)],[]⟩
 else ⟨0,0,0,0,140000000000,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,140000000000,0,159623903555,120424560368,0,[(10,92041227737)],[]⟩
 else (if j < 57 then ⟨0,0,-280000000000,0,140000000000,0,716900028970,0,0,[(5,115331490884)],[]⟩
 else ⟨0,0,0,0,140000000000,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-280000000000,0,140000000000,0,187592080801,0,0,[(9,64073050491)],[]⟩
 else ⟨0,-16161412471713,0,0,140000000000,0,679153722201,0,0,[(10,79998771701)],[]⟩)
 else (if j < 62 then ⟨0,-15601412471713,0,0,140000000000,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-16161412471713,0,0,140000000000,0,145357252527,156783191885,0,[(9,106307878766)],[]⟩
 else ⟨-280000000000,0,-560000000000,0,140000000000,0,808226256877,0,0,[(5,70665438367)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-280000000000,0,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨-280000000000,0,-560000000000,0,140000000000,0,312298625050,0,0,[(10,35332719184)],[]⟩)
 else (if j < 117 then ⟨0,-17157674753426,-280000000000,0,140000000000,0,719677468489,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-17157674753426,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨0,-17157674753426,-280000000000,0,140000000000,0,214443065475,0,0,[(8,72082181803)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-15881412471713,0,0,140000000000,0,251665131292,0,0,[],[]⟩
 else ⟨0,-15601412471713,0,0,140000000000,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-15881412471713,0,0,140000000000,0,140000000000,93333333333,0,[(8,111665131292)],[]⟩
 else (if j < 169 then ⟨-560000000000,0,-840000000000,0,140000000000,0,904807869749,0,0,[(5,25999385850)],[]⟩
 else ⟨-560000000000,0,0,0,140000000000,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-560000000000,0,-840000000000,0,140000000000,0,424585789676,0,0,[(8,16249616156)],[]⟩
 else ⟨-280000000000,-18713937035139,-560000000000,0,140000000000,0,750508755390,0,0,[],[]⟩)
 else (if j < 174 then ⟨-280000000000,-18713937035139,0,0,140000000000,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-280000000000,-18713937035139,-560000000000,0,140000000000,0,286626228171,0,0,[(7,50475313119)],[]⟩
 else ⟨0,-17157674753426,-280000000000,0,140000000000,0,632485214195,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-17157674753426,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨0,-17157674753426,-280000000000,0,140000000000,0,191875409390,0,0,[(7,82379636346)],[]⟩)
 else (if j < 181 then ⟨0,-15601412471713,0,0,140000000000,0,557670415724,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-15601412471713,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨0,-15601412471713,0,0,140000000000,0,140000000000,0,0,[(7,113102585997)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-840000000000,0,-1213333333333,0,140000000000,0,984255703447,0,0,[],[]⟩
 else ⟨-840000000000,0,0,0,140000000000,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-840000000000,0,-1120000000000,0,140000000000,0,631519617593,93333333333,0,[],[]⟩
 else (if j < 229 then ⟨-560000000000,-19687000778503,-840000000000,0,140000000000,0,782364382175,0,0,[],[]⟩
 else ⟨-560000000000,-19687000778503,0,0,140000000000,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-560000000000,-19687000778503,-840000000000,0,140000000000,0,435217251676,0,0,[(9,14444103250)],[]⟩
 else ⟨-280000000000,-18713937035139,-560000000000,0,140000000000,0,593214962789,0,0,[(11,32120653803)],[]⟩)
 else (if j < 234 then ⟨-280000000000,-18713937035139,0,0,140000000000,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-280000000000,-18713937035139,-560000000000,0,140000000000,0,269205661974,0,0,[(7,50475313119)],[]⟩
 else ⟨0,-17157674753426,-280000000000,0,140000000000,0,473103002137,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-17157674753426,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨0,-17157674753426,-280000000000,0,140000000000,0,175369597312,0,0,[(6,94731306566)],[]⟩)
 else (if j < 241 then ⟨0,-15601412471713,0,0,140000000000,0,409350271124,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-15601412471713,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨0,-15601412471713,0,0,140000000000,0,140000000000,0,0,[(6,130574747826)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1120000000000,0,-1716663595918,0,140000000000,0,1030404517389,0,0,[],[]⟩
 else ⟨-1120000000000,0,0,0,140000000000,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-840000000000,-20660064521867,-1213333333333,0,140000000000,0,771774446177,0,0,[],[]⟩
 else (if j < 288 then ⟨-840000000000,-20660064521867,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨-560000000000,-19687000778503,-840000000000,0,140000000000,0,524501788281,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-560000000000,-19687000778503,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨-280000000000,-18713937035139,-560000000000,0,140000000000,0,297213272151,0,0,[(5,69011515362)],[]⟩)
 else (if j < 294 then ⟨-280000000000,-18713937035139,0,0,140000000000,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-280000000000,-18713937035139,-560000000000,0,140000000000,0,220391392607,0,0,[(10,31273738685)],[]⟩
 else ⟨0,-17157674753426,-280000000000,0,140000000000,0,180481274849,0,0,[(5,112023644874)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-17157674753426,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨0,-17157674753426,-280000000000,0,140000000000,0,140000000000,556533088552,0,[(10,111665131292)],[]⟩)
 else (if j < 301 then ⟨0,-15601412471713,0,0,140000000000,0,140000000000,0,0,[(5,146235393555)],[]⟩
 else (if j < 302 then ⟨0,-15601412471713,0,0,140000000000,0,0,0,0,[],[]⟩
 else ⟨0,-15601412471713,0,0,140000000000,0,140000000000,385474345151,0,[(10,111665131292)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨6867628629143,0,-1957232329527,6722980321,0,140000000000,864066713671,0,0,[],[]⟩
 else ⟨13700809061846,0,0,20858475411,611473030858,20858475411,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨8783355321215,-13353563199068,-2393748405895,82257143812,169407987480,0,1090746475165,0,0,[],[]⟩
 else (if j < 344 then ⟨14421979254476,-5317090300309,0,2476384052,526756261928,2476384052,0,0,0,[],[]⟩
 else ⟨6040025058630,-14746055287143,-3092911234127,180173426635,71491704657,140000000000,703298400762,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨14167889526834,-3892254973457,0,0,456855724438,29676147244,0,0,0,[],[]⟩
 else ⟨6320025058630,-13984389153110,-2812911234127,180173426635,71491704657,140000000000,371683743254,0,0,[(4,55832565646)],[]⟩)
 else (if j < 352 then ⟨13514746015894,-2919191230093,0,0,410198548891,76333322791,0,0,0,[],[]⟩
 else (if j < 353 then ⟨7832326394976,-9900844963510,-992534563694,26135759592,225529371700,140000000000,365955022185,0,0,[(4,279195768201)],[]⟩
 else ⟨13104285990012,-2233432141410,0,16403432303,354211587766,107575637625,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨8288334011615,-8601096641494,-536526947055,4134807512,239868914031,140000000000,267996128603,0,0,[],[]⟩
 else ⟨13032264170312,-865359856986,0,0,304222513423,128457415070,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-7741367361074,-256526947055,4134807512,240807343459,140000000000,215185810659,0,0,[(4,319251768727)],[]⟩
 else (if j < 392 then ⟨0,-622926278150,0,27579170277,250587537112,140000000000,0,0,0,[],[]⟩
 else ⟨8881412471713,0,-2899548946330,0,6722980321,0,1304492298302,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨13630719224227,0,0,0,668668162205,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨9074550169045,-12395224661965,-1990310789625,10857787834,177610515923,0,1448320325265,0,0,[(11,11421201693)],[]⟩
 else ⟨13968140005152,-7101894164808,0,9719686107,572385141521,9719686107,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨8783355321215,-13204344359463,-2393748405895,82257143812,169407987480,0,1055341889994,0,0,[],[]⟩
 else (if j < 404 then ⟨14481412471713,-4946884721550,0,0,487820612559,0,0,0,0,[],[]⟩
 else ⟨6040025058630,-14596836447538,-3092911234127,180173426635,71491704657,140000000000,468183806420,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨11934149336663,-4599857877600,0,6815783762,416238829353,140000000000,0,0,0,[],[]⟩
 else ⟨7336434351863,-11040044757113,-1542399617585,53122264981,198542866311,140000000000,377082825560,0,0,[(3,320534058409)],[]⟩)
 else (if j < 412 then ⟨12901159170948,-2919191230093,0,0,379519206644,107012665038,0,0,0,[],[]⟩
 else (if j < 413 then ⟨8008334011615,-9269862157591,-816526947055,4134807512,247530323780,140000000000,293930282764,0,0,[],[]⟩
 else ⟨12584906079792,-2233432141410,0,16403432303,328242592255,133544633136,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨8288334011615,-8377927190273,-536526947055,4134807512,245767022662,140000000000,205398794798,0,0,[(3,46266336495)],[]⟩
 else ⟨12801412471713,-861890530246,0,0,290945265123,140000000000,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-7465259834825,-239987717006,0,251665131292,140000000000,140000000000,0,0,[(3,403259090565)],[]⟩
 else (if j < 452 then ⟨0,-151074459788,0,1365180368,250587537112,140000000000,0,0,0,[],[]⟩
 else ⟨8848334011615,-12992423476353,-2424328172786,4134807512,140000000000,0,2054156591363,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨13921412471713,-5977660715004,0,0,322236309473,0,0,0,0,[],[]⟩
 else ⟨9037999019666,-12346521483151,-2026861939004,15426681506,166827082963,0,1445593968512,0,0,[(2,27543062373)],[]⟩)
 else (if j < 460 then ⟨14201412471713,-6464115558358,0,0,528976071911,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨9408334011615,-11336434121259,-1656526947055,4134807512,223036595046,0,878372795382,0,0,[(11,22922768780)],[]⟩
 else ⟨14481412471713,-4605908246289,0,0,442633064920,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨8652858628135,-11058788932981,-1552534563694,26135759592,225529371700,53716735428,370507459072,0,0,[],[]⟩
 else ⟨12401519903955,-3892254973457,0,0,368537243294,117994628388,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨7728334011615,-9923304854190,-1096526947055,4134807512,247530323780,140000000000,261546865504,0,0,[],[]⟩
 else (if j < 472 then ⟨12241412471713,-2895096052494,0,0,342516008749,140000000000,0,0,0,[],[]⟩
 else ⟨8041412471713,-8960469953888,-799987717006,0,251665131292,140000000000,140000000000,0,0,[(2,463815517076)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨12937902012617,-1734355256144,0,727108434,311832056139,119030101268,0,0,0,[],[]⟩
 else ⟨8321412471713,-8072061588806,-519987717006,0,251665131292,140000000000,140000000000,0,0,[(2,493223504556)],[]⟩)
 else (if j < 480 then ⟨12801412471713,-782739808158,0,0,251369904079,140000000000,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-7280000000000,-239987717006,0,251665131292,140000000000,188604251996,0,0,[(2,424715209213)],[]⟩
 else ⟨0,-1341247261319,0,6722980321,0,140000000000,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-12893188096058,-2942980097664,0,0,0,251665131292,0,0,[],[]⟩
 else ⟨11121412471713,-5613188096058,0,0,0,140000000000,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-11976281127010,-2461365410746,0,0,0,251665131292,0,0,[],[]⟩
 else (if j < 520 then ⟨11401412471713,-4696281127010,0,0,0,140000000000,0,0,0,[],[]⟩
 else ⟨0,-11096249516383,-1979750723828,0,0,0,251665131292,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨11681412471713,-3779374157962,0,0,0,140000000000,0,0,0,[],[]⟩
 else ⟨0,-10334583382350,-1498136036910,0,0,0,251665131292,0,0,[],[]⟩)
 else (if j < 528 then ⟨11961412471713,-3017708023929,0,0,0,140000000000,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-9572917248316,-1079987717006,0,0,0,251665131292,0,0,[],[]⟩
 else ⟨12241412471713,-2256041889895,0,0,0,140000000000,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-8811251114282,-799987717006,0,0,0,251665131292,0,0,[],[]⟩
 else ⟨12521412471713,-1494375755862,0,0,0,140000000000,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7922842749201,-519987717006,0,0,0,251665131292,0,0,[],[]⟩
 else (if j < 540 then ⟨12801412471713,-1238784232633,0,0,0,140000000000,0,0,0,[],[]⟩
 else ⟨0,-7034434384120,-239987717006,0,0,0,251665131292,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-300984598817,0,0,0,140000000000,0,0,0,[],[]⟩
 else ⟨11121412471713,-5613188096058,0,0,0,140000000000,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-11976281127010,-2469635025770,0,0,0,251665131292,0,0,[],[]⟩
 else (if j < 580 then ⟨10265007197976,-4696281127010,0,0,0,140000000000,0,0,0,[],[]⟩
 else ⟨0,-11059374157962,-1988020338852,0,0,0,251665131292,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨10821085224953,-3779374157962,0,0,0,140000000000,0,0,0,[],[]⟩
 else ⟨0,-10185364542744,-1506405651935,0,0,0,251665131292,0,0,[],[]⟩)
 else (if j < 588 then ⟨11961412471713,-3378909649460,0,0,0,140000000000,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-9423698408711,-1079987717006,0,0,0,251665131292,0,0,[],[]⟩
 else ⟨11896040624832,-2256041889895,0,0,0,140000000000,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-8662032274677,-799987717006,0,0,0,251665131292,0,0,[],[]⟩
 else ⟨12521412471713,-1494375755862,0,0,9606921581,140000000000,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-7773623909596,-519987717006,0,0,0,251665131292,0,0,[],[]⟩
 else (if j < 600 then ⟨12801412471713,-654673861065,0,0,187336930532,140000000000,0,0,0,[],[]⟩
 else ⟨0,-6885215544514,-239987717006,0,0,0,251665131292,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,187336930532,140000000000,0,0,0,[],[]⟩
 else ⟨14423562437352,-4474131161371,0,0,0,0,0,0,0,[],[⟨1,1,136,74049988546⟩]⟩)
 else (if j < 641 then ⟨0,-11059374157962,-1996289953877,0,0,0,251665131292,0,0,[],[]⟩
 else (if j < 644 then ⟨15126792213159,-3095699394459,0,0,0,0,0,0,0,[],[⟨1,2,122,191595317955⟩]⟩
 else ⟨0,-10142467188914,-1514675266959,0,0,0,251665131292,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨15985218318318,-2196869589969,0,0,0,0,0,0,0,[],[⟨1,2,122,203967641101⟩]⟩
 else ⟨0,-9274479569106,-1079987717006,0,0,0,251665131292,0,0,[],[]⟩)
 else (if j < 652 then ⟨13366034072636,-1685876939987,0,0,0,129279051502,0,0,0,[],[⟨1,2,122,151700438495⟩]⟩
 else (if j < 653 then ⟨0,-8512813435072,-814234414436,0,0,0,251665131292,0,0,[],[]⟩
 else ⟨13937755502488,-1040314808566,0,0,0,126512755184,0,0,0,[],[⟨1,2,122,191099689075⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7624405069991,-671251005122,0,0,0,251665131292,0,0,[],[]⟩
 else ⟨13643821404849,-542439763312,0,0,0,117482834241,0,0,0,[],[⟨2,1,286,130688539320⟩]⟩)
 else (if j < 661 then ⟨0,-6735996704909,-528267595808,0,0,0,251665131292,0,0,[],[]⟩
 else (if j < 701 then ⟨0,260140921538,0,0,0,130129797299,0,0,0,[],[⟨1,2,122,62112517058⟩,⟨2,1,286,70203923518⟩]⟩
 else ⟨15795647175695,-4343691896005,0,0,0,0,0,0,0,[],[⟨1,2,156,399594068213⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨15927809548410,-3892254973457,0,0,0,0,0,0,0,[],[⟨1,2,156,96666666667⟩,⟨1,1,162,389865205015⟩]⟩
 else ⟨16014476215077,-2919191230093,0,0,0,0,0,0,0,[],[⟨1,1,162,486531871682⟩]⟩)
 else (if j < 717 then ⟨15165438141328,-1905363495357,0,0,0,49070399144,0,0,0,[],[⟨1,1,162,412716826247⟩]⟩
 else (if j < 721 then ⟨14586908322005,-891535760622,0,0,283739004872,60050513553,0,0,0,[],[⟨1,1,162,93253060674⟩]⟩
 else ⟨0,-28956512206,0,0,179481416166,74609419803,0,0,0,[],[⟨1,1,162,126742231048⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-3944849179626,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨15068115873902,-4916139894720,0,10261952922,0,0,0,0,0,[],[⟨1,2,186,583731628074⟩]⟩
 else ⟨15430211497279,-4127999934864,0,0,0,0,0,0,0,[],[⟨1,2,186,583731628074⟩]⟩))
 else (if j < 777 then ⟨15740249258993,-3273262983917,0,0,0,0,0,0,0,[],[⟨1,2,186,568712747216⟩]⟩
 else (if j < 781 then ⟨16126464921039,-1885280730650,0,0,0,0,0,0,0,[],[⟨1,2,186,515604916193⟩]⟩
 else ⟨0,-805160687277,0,0,0,0,0,0,0,[],[⟨1,2,186,458453484524⟩]⟩))))))))

def p37_e30T29W1350 : Book := ⟨37,true,false,98374538610648,-142843662358564,7561816724305,0,10933749126852,634554351825207,140000000000,6722980321,⟨80,24,7,0,0,0,0,0⟩,p37_e30T29W1350Rates⟩
def p37_e30T29W1350Root : AcrossRates := ⟨0,0,-80000000000,1536363344861,0,0,1,30⟩
def p37_e30T29W1350Exterior : FrontRates := ⟨20000000000,0,0,0⟩

theorem p37_e30T29W1350_upper : weightedUpper p37_e30T29W1350 = -725609643418 := by decide +kernel

theorem p37_e30T29W1350_private : PrivOK p37_e30T29W1350 := by
  have a : groups.all (fun p => (p37_e30T29W1350.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_e30T29W1350Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_e30T29W1350Test0 : p37_e30T29W1350Keys0.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_e30T29W1350Test2 : p37_e30T29W1350Keys2.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_e30T29W1350Test4 : p37_e30T29W1350Keys4.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_e30T29W1350Test6 : p37_e30T29W1350Keys6.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_e30T29W1350Test8 : p37_e30T29W1350Keys8.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_e30T29W1350Test10 : p37_e30T29W1350Keys10.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_e30T29W1350Test12 : p37_e30T29W1350Keys12.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_e30T29W1350Test14 : p37_e30T29W1350Keys14.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_e30T29W1350Test16 : p37_e30T29W1350Keys16.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_e30T29W1350Test18 : p37_e30T29W1350Keys18.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_e30T29W1350Test20 : p37_e30T29W1350Keys20.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_e30T29W1350Test22 : p37_e30T29W1350Keys22.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_e30T29W1350Test24 : p37_e30T29W1350Keys24.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_e30T29W1350Test26 : p37_e30T29W1350Keys26.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_e30T29W1350Test28 : p37_e30T29W1350Keys28.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_e30T29W1350Test30 : p37_e30T29W1350Keys30.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_e30T29W1350Test32 : p37_e30T29W1350Keys32.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_e30T29W1350Test34 : p37_e30T29W1350Keys34.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_e30T29W1350Test36 : p37_e30T29W1350Keys36.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_e30T29W1350Test38 : p37_e30T29W1350Keys38.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_e30T29W1350Test40 : p37_e30T29W1350Keys40.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_e30T29W1350Test42 : p37_e30T29W1350Keys42.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_e30T29W1350Test44 : p37_e30T29W1350Keys44.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_e30T29W1350Test46 : p37_e30T29W1350Keys46.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_e30T29W1350Test48 : p37_e30T29W1350Keys48.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_e30T29W1350Test50 : p37_e30T29W1350Keys50.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_e30T29W1350Test52 : p37_e30T29W1350Keys52.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_e30T29W1350Test54 : p37_e30T29W1350Keys54.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_e30T29W1350Test56 : p37_e30T29W1350Keys56.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_e30T29W1350Test58 : p37_e30T29W1350Keys58.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_e30T29W1350Test60 : p37_e30T29W1350Keys60.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_e30T29W1350Test62 : p37_e30T29W1350Keys62.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_e30T29W1350Test64 : p37_e30T29W1350Keys64.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_e30T29W1350Test66 : p37_e30T29W1350Keys66.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_e30T29W1350Test68 : p37_e30T29W1350Keys68.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_e30T29W1350Test70 : p37_e30T29W1350Keys70.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_e30T29W1350Test72 : p37_e30T29W1350Keys72.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_e30T29W1350Test74 : p37_e30T29W1350Keys74.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_e30T29W1350Test76 : p37_e30T29W1350Keys76.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_e30T29W1350Test78 : p37_e30T29W1350Keys78.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_e30T29W1350Test80 : p37_e30T29W1350Keys80.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_e30T29W1350Test82 : p37_e30T29W1350Keys82.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_e30T29W1350Test84 : p37_e30T29W1350Keys84.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_e30T29W1350Test86 : p37_e30T29W1350Keys86.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_e30T29W1350Test88 : p37_e30T29W1350Keys88.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_e30T29W1350Test90 : p37_e30T29W1350Keys90.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_e30T29W1350Test92 : p37_e30T29W1350Keys92.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_e30T29W1350Test94 : p37_e30T29W1350Keys94.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_e30T29W1350Test96 : p37_e30T29W1350Keys96.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_e30T29W1350Test98 : p37_e30T29W1350Keys98.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_e30T29W1350Test100 : p37_e30T29W1350Keys100.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_e30T29W1350Test102 : p37_e30T29W1350Keys102.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_e30T29W1350Test104 : p37_e30T29W1350Keys104.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_e30T29W1350Test106 : p37_e30T29W1350Keys106.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_e30T29W1350Test108 : p37_e30T29W1350Keys108.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_e30T29W1350Test110 : p37_e30T29W1350Keys110.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_e30T29W1350Test112 : p37_e30T29W1350Keys112.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_e30T29W1350Test114 : p37_e30T29W1350Keys114.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_e30T29W1350Test116 : p37_e30T29W1350Keys116.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_e30T29W1350Test118 : p37_e30T29W1350Keys118.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_e30T29W1350Test120 : p37_e30T29W1350Keys120.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_e30T29W1350Test122 : p37_e30T29W1350Keys122.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_e30T29W1350Test124 : p37_e30T29W1350Keys124.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_e30T29W1350Test126 : p37_e30T29W1350Keys126.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_e30T29W1350Test128 : p37_e30T29W1350Keys128.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_e30T29W1350Test130 : p37_e30T29W1350Keys130.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_e30T29W1350Test132 : p37_e30T29W1350Keys132.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_e30T29W1350Test134 : p37_e30T29W1350Keys134.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_e30T29W1350Test136 : p37_e30T29W1350Keys136.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_e30T29W1350Test138 : p37_e30T29W1350Keys138.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_e30T29W1350Test140 : p37_e30T29W1350Keys140.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_e30T29W1350Test142 : p37_e30T29W1350Keys142.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_e30T29W1350Test144 : p37_e30T29W1350Keys144.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_e30T29W1350Test146 : p37_e30T29W1350Keys146.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_e30T29W1350Test148 : p37_e30T29W1350Keys148.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_e30T29W1350Test150 : p37_e30T29W1350Keys150.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_e30T29W1350Test152 : p37_e30T29W1350Keys152.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_e30T29W1350Test154 : p37_e30T29W1350Keys154.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_e30T29W1350Test156 : p37_e30T29W1350Keys156.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_e30T29W1350Test158 : p37_e30T29W1350Keys158.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel
private def p37_e30T29W1350Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_e30T29W1350Test160 : p37_e30T29W1350Keys160.all (width37Test p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0) = true := by decide +kernel

theorem p37_e30T29W1350_checked : Width37Checked p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior 1350 0 := by
  apply width37_of_test
  rw [show groups = p37_e30T29W1350Keys0 ++ p37_e30T29W1350Keys2 ++ p37_e30T29W1350Keys4 ++ p37_e30T29W1350Keys6 ++ p37_e30T29W1350Keys8 ++ p37_e30T29W1350Keys10 ++ p37_e30T29W1350Keys12 ++ p37_e30T29W1350Keys14 ++ p37_e30T29W1350Keys16 ++ p37_e30T29W1350Keys18 ++ p37_e30T29W1350Keys20 ++ p37_e30T29W1350Keys22 ++ p37_e30T29W1350Keys24 ++ p37_e30T29W1350Keys26 ++ p37_e30T29W1350Keys28 ++ p37_e30T29W1350Keys30 ++ p37_e30T29W1350Keys32 ++ p37_e30T29W1350Keys34 ++ p37_e30T29W1350Keys36 ++ p37_e30T29W1350Keys38 ++ p37_e30T29W1350Keys40 ++ p37_e30T29W1350Keys42 ++ p37_e30T29W1350Keys44 ++ p37_e30T29W1350Keys46 ++ p37_e30T29W1350Keys48 ++ p37_e30T29W1350Keys50 ++ p37_e30T29W1350Keys52 ++ p37_e30T29W1350Keys54 ++ p37_e30T29W1350Keys56 ++ p37_e30T29W1350Keys58 ++ p37_e30T29W1350Keys60 ++ p37_e30T29W1350Keys62 ++ p37_e30T29W1350Keys64 ++ p37_e30T29W1350Keys66 ++ p37_e30T29W1350Keys68 ++ p37_e30T29W1350Keys70 ++ p37_e30T29W1350Keys72 ++ p37_e30T29W1350Keys74 ++ p37_e30T29W1350Keys76 ++ p37_e30T29W1350Keys78 ++ p37_e30T29W1350Keys80 ++ p37_e30T29W1350Keys82 ++ p37_e30T29W1350Keys84 ++ p37_e30T29W1350Keys86 ++ p37_e30T29W1350Keys88 ++ p37_e30T29W1350Keys90 ++ p37_e30T29W1350Keys92 ++ p37_e30T29W1350Keys94 ++ p37_e30T29W1350Keys96 ++ p37_e30T29W1350Keys98 ++ p37_e30T29W1350Keys100 ++ p37_e30T29W1350Keys102 ++ p37_e30T29W1350Keys104 ++ p37_e30T29W1350Keys106 ++ p37_e30T29W1350Keys108 ++ p37_e30T29W1350Keys110 ++ p37_e30T29W1350Keys112 ++ p37_e30T29W1350Keys114 ++ p37_e30T29W1350Keys116 ++ p37_e30T29W1350Keys118 ++ p37_e30T29W1350Keys120 ++ p37_e30T29W1350Keys122 ++ p37_e30T29W1350Keys124 ++ p37_e30T29W1350Keys126 ++ p37_e30T29W1350Keys128 ++ p37_e30T29W1350Keys130 ++ p37_e30T29W1350Keys132 ++ p37_e30T29W1350Keys134 ++ p37_e30T29W1350Keys136 ++ p37_e30T29W1350Keys138 ++ p37_e30T29W1350Keys140 ++ p37_e30T29W1350Keys142 ++ p37_e30T29W1350Keys144 ++ p37_e30T29W1350Keys146 ++ p37_e30T29W1350Keys148 ++ p37_e30T29W1350Keys150 ++ p37_e30T29W1350Keys152 ++ p37_e30T29W1350Keys154 ++ p37_e30T29W1350Keys156 ++ p37_e30T29W1350Keys158 ++ p37_e30T29W1350Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_e30T29W1350Test0, p37_e30T29W1350Test2, p37_e30T29W1350Test4, p37_e30T29W1350Test6, p37_e30T29W1350Test8, p37_e30T29W1350Test10, p37_e30T29W1350Test12, p37_e30T29W1350Test14, p37_e30T29W1350Test16, p37_e30T29W1350Test18, p37_e30T29W1350Test20, p37_e30T29W1350Test22, p37_e30T29W1350Test24, p37_e30T29W1350Test26, p37_e30T29W1350Test28, p37_e30T29W1350Test30, p37_e30T29W1350Test32, p37_e30T29W1350Test34, p37_e30T29W1350Test36, p37_e30T29W1350Test38, p37_e30T29W1350Test40, p37_e30T29W1350Test42, p37_e30T29W1350Test44, p37_e30T29W1350Test46, p37_e30T29W1350Test48, p37_e30T29W1350Test50, p37_e30T29W1350Test52, p37_e30T29W1350Test54, p37_e30T29W1350Test56, p37_e30T29W1350Test58, p37_e30T29W1350Test60, p37_e30T29W1350Test62, p37_e30T29W1350Test64, p37_e30T29W1350Test66, p37_e30T29W1350Test68, p37_e30T29W1350Test70, p37_e30T29W1350Test72, p37_e30T29W1350Test74, p37_e30T29W1350Test76, p37_e30T29W1350Test78, p37_e30T29W1350Test80, p37_e30T29W1350Test82, p37_e30T29W1350Test84, p37_e30T29W1350Test86, p37_e30T29W1350Test88, p37_e30T29W1350Test90, p37_e30T29W1350Test92, p37_e30T29W1350Test94, p37_e30T29W1350Test96, p37_e30T29W1350Test98, p37_e30T29W1350Test100, p37_e30T29W1350Test102, p37_e30T29W1350Test104, p37_e30T29W1350Test106, p37_e30T29W1350Test108, p37_e30T29W1350Test110, p37_e30T29W1350Test112, p37_e30T29W1350Test114, p37_e30T29W1350Test116, p37_e30T29W1350Test118, p37_e30T29W1350Test120, p37_e30T29W1350Test122, p37_e30T29W1350Test124, p37_e30T29W1350Test126, p37_e30T29W1350Test128, p37_e30T29W1350Test130, p37_e30T29W1350Test132, p37_e30T29W1350Test134, p37_e30T29W1350Test136, p37_e30T29W1350Test138, p37_e30T29W1350Test140, p37_e30T29W1350Test142, p37_e30T29W1350Test144, p37_e30T29W1350Test146, p37_e30T29W1350Test148, p37_e30T29W1350Test150, p37_e30T29W1350Test152, p37_e30T29W1350Test154, p37_e30T29W1350Test156, p37_e30T29W1350Test158, p37_e30T29W1350Test160]

end Erdos151.Order67.Master
