import order67_lean.master.SevenCheck

/-! Integer prices for H = 35 at 32 ≤ E ≤ 32. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p35_e32Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,148213572,0,278809263,0,0,[(9,673247720)],[]⟩
 else ⟨0,0,0,0,2450238660,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,24702262,148213572,0,172915834,220382206,148213572,[(10,779141148)],[]⟩
 else (if j < 57 then ⟨0,0,-345831669,0,148213572,0,382062283,0,0,[(8,569994700)],[]⟩
 else ⟨-293825717967,0,0,0,148213572,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-57857750,0,-345831669,7232219,148213572,0,172915834,720002661,0,[(9,779141148)],[]⟩
 else ⟨0,-25454173720,0,0,148213572,0,225061101,0,0,[(8,726995881)],[]⟩)
 else (if j < 62 then ⟨0,-296002297988,0,0,148213572,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-25871650822,-49404524,21176411,148213572,0,172915834,0,127058463,[(9,779141148)],[]⟩
 else ⟨-345831669,0,-691663338,0,148213572,0,519113529,0,0,[(7,432943454)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-132683961800,0,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨-345831669,0,-691663338,0,148213572,0,490625324,0,0,[(8,606212609)],[]⟩)
 else (if j < 117 then ⟨0,-28269250766,-345831669,0,148213572,0,335386244,0,0,[(7,616670739)],[]⟩
 else (if j < 118 then ⟨0,-268098182958,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨-110848460,-28574084031,-395236193,13856057,148213572,0,292733557,0,0,[(8,752365463)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-25179423282,0,0,148213572,0,952056982,0,0,[],[]⟩
 else ⟨0,-135434727800,0,0,148213572,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-25602858308,-98809048,22558142,148213572,0,172915834,0,135348853,[(8,779141148)],[]⟩
 else (if j < 169 then ⟨-691663338,0,-1037495006,0,148213572,0,657592606,0,0,[(5,294464376)],[]⟩
 else ⟨-78970043078,0,0,0,148213572,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-691663338,0,-1037495006,0,148213572,0,775483555,0,0,[(7,470202654)],[]⟩
 else ⟨-345831669,-31732637735,-691663338,0,148213572,0,483084132,0,0,[(6,468972851)],[]⟩)
 else (if j < 174 then ⟨-345831669,-239502404590,0,0,148213572,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-345831669,-31732637735,-741067862,0,148213572,0,447396048,0,0,[(7,668905475)],[]⟩
 else ⟨0,-28269250766,-345831669,0,148213572,0,273151525,0,0,[(6,678905457)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-121759509952,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨0,-28269250766,-444640717,0,148213572,0,223024339,0,0,[(7,855905498)],[]⟩)
 else (if j < 181 then ⟨0,-25052886417,0,0,148213572,0,1034212955,0,0,[(7,761348885)],[]⟩
 else (if j < 182 then ⟨0,-82294995055,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨0,-25349313562,-148213572,24702262,148213572,0,172915834,0,148213572,[(7,779141148)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-1037495006,0,-1469287090,0,148213572,0,952056982,0,0,[],[]⟩
 else ⟨-52113083717,0,0,0,148213572,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-1037495006,0,-1383326675,0,148213572,0,1289812559,0,0,[(8,216642035)],[]⟩
 else (if j < 229 then ⟨-691663338,-34041562381,-1037495006,0,148213572,0,952056982,0,0,[],[]⟩
 else ⟨-691663338,-210214962884,0,0,148213572,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-691663338,-34041562381,-1086899531,0,148213572,0,172915834,27811103383,0,[(6,779141148)],[]⟩
 else ⟨-345831669,-31732637735,-691663338,0,148213572,0,437224810,0,0,[(5,514832173)],[]⟩)
 else (if j < 234 then ⟨-345831669,-107738460436,0,0,148213572,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-345831669,-31732637735,-790472386,0,148213572,0,409115245,0,0,[(6,748677768)],[]⟩
 else ⟨0,-28269250766,-345831669,0,148213572,0,313695263,0,0,[(6,638361719)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-73362742936,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨-197618096,-28812700531,-494045241,24702262,148213572,0,172915834,3241747637,148213572,[(6,1451098105)],[]⟩)
 else (if j < 241 then ⟨0,-24975630435,0,0,148213572,0,723439960,0,0,[(6,847696628)],[]⟩
 else (if j < 242 then ⟨0,-56012221672,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨0,-25349313562,-197618096,24702262,148213572,0,173127974,0,148213572,[(6,1134411236)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1383326675,0,-3373401055,0,148213572,0,952056982,0,0,[],[]⟩
 else ⟨-35998908100,0,0,0,148213572,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-1037495006,-36350487027,-1686054163,0,148213572,0,952056982,0,0,[],[]⟩
 else (if j < 288 then ⟨-1037495006,-180235857841,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨-691663338,-34041562381,-1037495006,0,148213572,0,613430794,0,0,[(3,338626189)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-691663338,-93371579251,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨-345831669,-31880851307,-691663338,0,172915834,0,172915834,0,0,[(3,732999129),(5,46142019)],[]⟩)
 else (if j < 294 then ⟨-49046779622,-31732637735,0,0,148213572,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-345831669,-31732637735,-839876910,0,148213572,0,304788233,2174478791,0,[(10,647268750)],[]⟩
 else ⟨0,-28417464338,-345831669,0,172915834,0,172915834,0,0,[(2,69996268),(5,709144880)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-49451452416,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨-197618096,-28812700531,-543449765,24702262,148213572,0,172915834,2516842204,148213572,[(10,779141148)],[]⟩)
 else (if j < 301 then ⟨0,-24954077369,0,0,172915834,0,172915834,0,0,[(5,848525480)],[]⟩
 else (if j < 302 then ⟨0,-40472232033,0,0,148213572,0,0,0,0,[],[]⟩
 else ⟨0,-25349313562,-247022621,24702262,148213572,0,172915834,1729687384,148213572,[(10,779141148)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨16129312738,0,-12306018088,590523641,268936500,148213572,952056982,0,0,[],[]⟩
 else ⟨-7161571845,0,0,24702262,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨15723263103,-26052977870,-12125210447,684508804,267548178,148213572,952056982,0,0,[],[]⟩
 else (if j < 344 then ⟨23373132597,-165358664819,0,24702262,0,0,0,0,0,[],[]⟩
 else ⟨15854887603,-23585796976,-12047137739,711284700,240772282,148213572,601774618,0,0,[(3,350282365)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨20853501867,-77237006164,0,86457917,0,148213572,0,0,0,[],[]⟩
 else ⟨18714405498,-14041601677,-8559198288,397073922,451371066,148213572,172915834,0,0,[(4,871105845)],[]⟩)
 else (if j < 352 then ⟨21276465877,-45938590284,0,24702262,0,148213572,0,0,0,[],[]⟩
 else (if j < 353 then ⟨19688559947,-10697098495,-7748914413,318533574,611846701,148213572,602320950,0,0,[(4,1049603635)],[]⟩
 else ⟨21572893022,-30292532355,0,24702262,0,148213572,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨20790687055,-7064656830,-6646787305,223996645,706383631,148213572,357416399,0,0,[(4,1236099716)],[]⟩
 else ⟨21869320166,-20786326740,0,24702262,0,148213572,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-3291302152,-5466375189,121631214,800920561,148213572,172915834,0,0,[(4,1270156278)],[]⟩
 else (if j < 392 then ⟨0,-14350047282,0,24702262,0,148213572,0,0,0,[],[]⟩
 else ⟨15262631496,0,-21637579991,952056982,0,0,3951055131,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-842062707,0,0,24702262,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨19345402967,-24954798273,-11828208545,484939507,467117475,0,952056982,0,0,[],[]⟩
 else ⟨23027300928,-150135494618,0,24702262,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨16167903820,-24893423829,-11569409551,628928715,323128268,148213572,952056982,0,0,[],[]⟩
 else (if j < 404 then ⟨23373132597,-67477807709,0,24702262,0,0,0,0,0,[],[]⟩
 else ⟨17539677876,-18888114601,-9941149898,500685916,451371066,148213572,952056982,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨20853501867,-42285631396,0,86457917,0,148213572,0,0,0,[],[]⟩
 else ⟨19168204266,-13080043139,-8290946801,340349076,600869553,148213572,810535451,0,0,[(3,934575076)],[]⟩)
 else (if j < 412 then ⟨21276465877,-27596546138,0,24702262,0,148213572,0,0,0,[],[]⟩
 else (if j < 413 then ⟨21311998256,-7525907300,-6097764245,115603786,800920561,148213572,476271219,0,0,[(3,1175850008)],[]⟩
 else ⟨21572893022,-18862945820,0,24702262,0,148213572,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨21650272645,-5231504922,-5814600480,109585581,831633047,148213572,224598853,0,0,[(2,421064470),(3,922216292)],[]⟩
 else ⟨21869320166,-12941736559,0,24702262,0,148213572,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-3238137435,-5584396021,121631214,830425769,148213572,172915834,0,0,[(2,692943481),(3,798556678)],[]⟩
 else (if j < 452 then ⟨0,-8627607903,0,24702262,0,148213572,0,0,0,[],[]⟩
 else ⟨18748761551,-28985925416,-13923867825,516290726,312080386,0,4274907524,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨22681469260,-134220661080,0,24702262,0,0,0,0,0,[],[]⟩
 else ⟨18644923588,-26831465927,-13163509247,572499430,323128268,0,2303542425,0,0,[],[]⟩)
 else (if j < 460 then ⟨23027300928,-60143062277,0,24702262,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨22285769534,-14357471084,-7566475398,160622645,791434338,0,2311927320,0,0,[(2,123953527)],[]⟩
 else ⟨23373132597,-35233645991,0,24702262,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨19503970113,-13964775110,-7976857662,255149387,696907596,148213572,1128376327,0,0,[(2,811533150)],[]⟩
 else ⟨20908957501,-24542668755,0,60242878,0,148213572,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨21001715440,-9640001562,-6559064820,111160179,840896803,148213572,601129669,0,0,[(2,1001721826)],[]⟩
 else (if j < 472 then ⟨21276465877,-16591319650,0,24702262,0,148213572,0,0,0,[],[]⟩
 else ⟨21342185505,-7176926693,-6147168770,100149449,851907533,148213572,222839344,0,0,[(2,1086731761)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨21572893022,-11243221463,0,24702262,0,148213572,0,0,0,[],[]⟩
 else ⟨21605676301,-4983279270,-5850741625,108383536,843673446,148213572,172915834,0,0,[(2,1190986514)],[]⟩)
 else (if j < 480 then ⟨21869320166,-7338457859,0,24702262,0,148213572,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-3167041788,-5577223649,119838121,832218862,148213572,222547014,0,0,[(2,1287411951)],[]⟩
 else ⟨0,-4335778370,0,24702262,0,148213572,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-16033995161,-9219963088,0,0,0,952056982,0,0,[],[]⟩
 else ⟨-19257861818,-142444842682,0,5267118647,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-13007122550,-7618121967,0,0,0,952056982,0,0,[],[]⟩
 else (if j < 520 then ⟨23224919025,-30756729791,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-10375564371,-7085854728,0,0,0,952056982,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨23570750694,-19520519329,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-7935766573,-6789427583,0,0,0,952056982,0,0,[],[]⟩)
 else (if j < 528 then ⟨23916582363,-12648663041,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-6004989646,-6493000438,0,0,0,952056982,0,0,[],[]⟩
 else ⟨21304193694,-9184924958,0,0,0,148213572,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-4074212720,-6196573294,0,0,0,952056982,0,0,[],[]⟩
 else ⟨17363384974,-4526323815,0,0,0,148213572,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-2143435794,-5900146149,0,0,0,952056982,0,0,[],[]⟩
 else (if j < 540 then ⟨18306419546,-2628055549,0,0,0,148213572,0,0,0,[],[]⟩
 else ⟨0,-243647141,-5603719004,0,0,0,952056982,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-942061438,0,0,0,148213572,0,0,0,[],[]⟩
 else ⟨-39421022677,-202997533191,0,7787513754,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-12987400692,-7861384394,0,0,0,952056982,0,0,[],[]⟩
 else (if j < 580 then ⟨17405202170,-30446551258,0,727464607,0,0,0,0,0,[],[]⟩
 else ⟨0,-10311055245,-7135259252,0,0,0,952056982,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨23570750694,-10117527865,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-7722785293,-6838832107,0,0,0,952056982,0,0,[],[]⟩)
 else (if j < 588 then ⟨22839340505,-7485969686,0,0,331457874,58802545,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-5863184189,-6542404962,0,0,0,952056982,0,0,[],[]⟩
 else ⟨22874452818,-5685479903,0,0,761599751,71868287,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-3801055558,-6245977818,0,0,0,952056982,0,0,[],[]⟩
 else ⟨21860741326,-4617849292,0,0,1017087104,137375219,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-1847008649,-5949550673,0,0,0,952056982,0,0,[],[]⟩
 else (if j < 600 then ⟨23171895774,-2009271914,0,0,917997103,86638854,0,0,0,[],[]⟩
 else ⟨0,0,-5653123528,0,0,0,952056982,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-973049711,0,0,817174891,148213572,0,0,0,[],[]⟩
 else ⟨22056616570,-29561299883,0,729444534,0,0,0,0,0,[],[⟨1,2,122,777875636⟩]⟩)
 else (if j < 641 then ⟨0,-10246546118,-7184663776,0,0,0,952056982,0,0,[],[]⟩
 else (if j < 644 then ⟨28213302248,-10266962542,0,0,0,0,0,0,0,[],[⟨1,2,122,773758592⟩]⟩
 else ⟨0,-7666034391,-6888236631,0,0,0,952056982,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨25089497696,-7865165154,0,0,0,12351131,0,0,0,[],[⟨2,1,286,456844477⟩]⟩
 else ⟨0,-5803949427,-6591809487,0,0,0,952056982,0,0,[],[]⟩)
 else (if j < 652 then ⟨22505641085,-5719275437,0,0,0,148213572,0,0,0,[],[⟨2,1,286,402499500⟩]⟩
 else (if j < 653 then ⟨0,-3744304655,-6295382342,0,0,0,952056982,0,0,[],[]⟩
 else ⟨24946379938,-3288974657,0,0,0,47066794,0,0,0,[],[⟨2,1,286,442958212⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1783439787,-5998955197,0,0,0,952056982,0,0,[],[]⟩
 else ⟨23735712827,-1084245327,0,0,0,63029295,0,0,0,[],[⟨2,1,286,393717782⟩]⟩)
 else (if j < 661 then ⟨0,0,-5702528052,0,0,0,952056982,0,0,[],[]⟩
 else (if j < 701 then ⟨0,318080157,0,0,0,29617381,0,0,0,[],[⟨2,1,286,432474622⟩]⟩
 else ⟨25348221537,-12270696138,0,0,0,0,0,0,0,[],[⟨1,1,162,1227069614⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨26225507009,-9235698584,0,0,0,0,0,0,0,[],[⟨1,1,162,1154462323⟩]⟩
 else ⟨26521934153,-6926773938,0,0,0,0,0,0,0,[],[⟨1,1,162,1154462323⟩]⟩)
 else (if j < 717 then ⟨25762391925,-4617849292,0,0,0,0,0,0,0,[],[⟨1,1,162,1154462323⟩]⟩
 else (if j < 721 then ⟨19812736153,-3720430025,0,0,1283524526,6304449,0,0,0,[],[]⟩
 else ⟨0,-3040263031,0,0,1283524526,32254563,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨24711273844,-11544623230,0,0,0,0,0,0,0,[],[⟨1,2,186,1154462323⟩]⟩
 else (if j < 769 then ⟨25003111546,-9328341661,0,0,0,0,0,0,0,[],[⟨1,2,186,1163726631⟩]⟩
 else ⟨24679520895,-9229790510,0,0,0,0,0,0,0,[],[⟨1,2,186,1384763980⟩]⟩))
 else (if j < 777 then ⟨23596654887,-8644982305,0,0,0,0,0,0,0,[],[⟨1,2,186,1557175624⟩]⟩
 else (if j < 781 then ⟨21995398705,-9150617333,0,31603965,0,0,0,0,0,[],[⟨1,2,186,1762782075⟩]⟩
 else ⟨0,-6240285079,0,31603965,0,0,0,0,0,[],[⟨1,2,186,1554901200⟩]⟩))))))))

def p35_e32 : Book := ⟨35,true,false,-54360499075,-343033412463,13011305110,1819096698,23664281958,1256753496472,148213572,24702262,⟨421,12,17,1,0,1,0,0⟩,p35_e32Rates⟩
def p35_e32Root : AcrossRates := ⟨20506642,55409833,1009539754,1171448354,-225992057,2613467986,4,32⟩

theorem p35_e32_upper : weightedUpper p35_e32 = -266778690 := by decide +kernel

theorem p35_e32_private : PrivOK p35_e32 := by
  have a : groups.all (fun p => (p35_e32.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_e32Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_e32Test0 : p35_e32Keys0.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_e32Test2 : p35_e32Keys2.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_e32Test4 : p35_e32Keys4.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_e32Test6 : p35_e32Keys6.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_e32Test8 : p35_e32Keys8.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_e32Test10 : p35_e32Keys10.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_e32Test12 : p35_e32Keys12.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_e32Test14 : p35_e32Keys14.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_e32Test16 : p35_e32Keys16.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_e32Test18 : p35_e32Keys18.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_e32Test20 : p35_e32Keys20.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_e32Test22 : p35_e32Keys22.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_e32Test24 : p35_e32Keys24.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_e32Test26 : p35_e32Keys26.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_e32Test28 : p35_e32Keys28.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_e32Test30 : p35_e32Keys30.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_e32Test32 : p35_e32Keys32.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_e32Test34 : p35_e32Keys34.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_e32Test36 : p35_e32Keys36.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_e32Test38 : p35_e32Keys38.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_e32Test40 : p35_e32Keys40.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_e32Test42 : p35_e32Keys42.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_e32Test44 : p35_e32Keys44.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_e32Test46 : p35_e32Keys46.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_e32Test48 : p35_e32Keys48.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_e32Test50 : p35_e32Keys50.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_e32Test52 : p35_e32Keys52.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_e32Test54 : p35_e32Keys54.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_e32Test56 : p35_e32Keys56.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_e32Test58 : p35_e32Keys58.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_e32Test60 : p35_e32Keys60.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_e32Test62 : p35_e32Keys62.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_e32Test64 : p35_e32Keys64.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_e32Test66 : p35_e32Keys66.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_e32Test68 : p35_e32Keys68.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_e32Test70 : p35_e32Keys70.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_e32Test72 : p35_e32Keys72.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_e32Test74 : p35_e32Keys74.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_e32Test76 : p35_e32Keys76.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_e32Test78 : p35_e32Keys78.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_e32Test80 : p35_e32Keys80.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_e32Test82 : p35_e32Keys82.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_e32Test84 : p35_e32Keys84.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_e32Test86 : p35_e32Keys86.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_e32Test88 : p35_e32Keys88.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_e32Test90 : p35_e32Keys90.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_e32Test92 : p35_e32Keys92.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_e32Test94 : p35_e32Keys94.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_e32Test96 : p35_e32Keys96.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_e32Test98 : p35_e32Keys98.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_e32Test100 : p35_e32Keys100.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_e32Test102 : p35_e32Keys102.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_e32Test104 : p35_e32Keys104.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_e32Test106 : p35_e32Keys106.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_e32Test108 : p35_e32Keys108.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_e32Test110 : p35_e32Keys110.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_e32Test112 : p35_e32Keys112.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_e32Test114 : p35_e32Keys114.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_e32Test116 : p35_e32Keys116.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_e32Test118 : p35_e32Keys118.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_e32Test120 : p35_e32Keys120.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_e32Test122 : p35_e32Keys122.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_e32Test124 : p35_e32Keys124.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_e32Test126 : p35_e32Keys126.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_e32Test128 : p35_e32Keys128.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_e32Test130 : p35_e32Keys130.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_e32Test132 : p35_e32Keys132.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_e32Test134 : p35_e32Keys134.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_e32Test136 : p35_e32Keys136.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_e32Test138 : p35_e32Keys138.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_e32Test140 : p35_e32Keys140.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_e32Test142 : p35_e32Keys142.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_e32Test144 : p35_e32Keys144.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_e32Test146 : p35_e32Keys146.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_e32Test148 : p35_e32Keys148.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_e32Test150 : p35_e32Keys150.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_e32Test152 : p35_e32Keys152.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_e32Test154 : p35_e32Keys154.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_e32Test156 : p35_e32Keys156.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_e32Test158 : p35_e32Keys158.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel
private def p35_e32Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_e32Test160 : p35_e32Keys160.all (sevenTest false p35_e32 p35_e32Root) = true := by decide +kernel

theorem p35_e32_checked : SevenChecked false p35_e32 p35_e32Root := by
  apply seven_of_test
  rw [show groups = p35_e32Keys0 ++ p35_e32Keys2 ++ p35_e32Keys4 ++ p35_e32Keys6 ++ p35_e32Keys8 ++ p35_e32Keys10 ++ p35_e32Keys12 ++ p35_e32Keys14 ++ p35_e32Keys16 ++ p35_e32Keys18 ++ p35_e32Keys20 ++ p35_e32Keys22 ++ p35_e32Keys24 ++ p35_e32Keys26 ++ p35_e32Keys28 ++ p35_e32Keys30 ++ p35_e32Keys32 ++ p35_e32Keys34 ++ p35_e32Keys36 ++ p35_e32Keys38 ++ p35_e32Keys40 ++ p35_e32Keys42 ++ p35_e32Keys44 ++ p35_e32Keys46 ++ p35_e32Keys48 ++ p35_e32Keys50 ++ p35_e32Keys52 ++ p35_e32Keys54 ++ p35_e32Keys56 ++ p35_e32Keys58 ++ p35_e32Keys60 ++ p35_e32Keys62 ++ p35_e32Keys64 ++ p35_e32Keys66 ++ p35_e32Keys68 ++ p35_e32Keys70 ++ p35_e32Keys72 ++ p35_e32Keys74 ++ p35_e32Keys76 ++ p35_e32Keys78 ++ p35_e32Keys80 ++ p35_e32Keys82 ++ p35_e32Keys84 ++ p35_e32Keys86 ++ p35_e32Keys88 ++ p35_e32Keys90 ++ p35_e32Keys92 ++ p35_e32Keys94 ++ p35_e32Keys96 ++ p35_e32Keys98 ++ p35_e32Keys100 ++ p35_e32Keys102 ++ p35_e32Keys104 ++ p35_e32Keys106 ++ p35_e32Keys108 ++ p35_e32Keys110 ++ p35_e32Keys112 ++ p35_e32Keys114 ++ p35_e32Keys116 ++ p35_e32Keys118 ++ p35_e32Keys120 ++ p35_e32Keys122 ++ p35_e32Keys124 ++ p35_e32Keys126 ++ p35_e32Keys128 ++ p35_e32Keys130 ++ p35_e32Keys132 ++ p35_e32Keys134 ++ p35_e32Keys136 ++ p35_e32Keys138 ++ p35_e32Keys140 ++ p35_e32Keys142 ++ p35_e32Keys144 ++ p35_e32Keys146 ++ p35_e32Keys148 ++ p35_e32Keys150 ++ p35_e32Keys152 ++ p35_e32Keys154 ++ p35_e32Keys156 ++ p35_e32Keys158 ++ p35_e32Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_e32Test0, p35_e32Test2, p35_e32Test4, p35_e32Test6, p35_e32Test8, p35_e32Test10, p35_e32Test12, p35_e32Test14, p35_e32Test16, p35_e32Test18, p35_e32Test20, p35_e32Test22, p35_e32Test24, p35_e32Test26, p35_e32Test28, p35_e32Test30, p35_e32Test32, p35_e32Test34, p35_e32Test36, p35_e32Test38, p35_e32Test40, p35_e32Test42, p35_e32Test44, p35_e32Test46, p35_e32Test48, p35_e32Test50, p35_e32Test52, p35_e32Test54, p35_e32Test56, p35_e32Test58, p35_e32Test60, p35_e32Test62, p35_e32Test64, p35_e32Test66, p35_e32Test68, p35_e32Test70, p35_e32Test72, p35_e32Test74, p35_e32Test76, p35_e32Test78, p35_e32Test80, p35_e32Test82, p35_e32Test84, p35_e32Test86, p35_e32Test88, p35_e32Test90, p35_e32Test92, p35_e32Test94, p35_e32Test96, p35_e32Test98, p35_e32Test100, p35_e32Test102, p35_e32Test104, p35_e32Test106, p35_e32Test108, p35_e32Test110, p35_e32Test112, p35_e32Test114, p35_e32Test116, p35_e32Test118, p35_e32Test120, p35_e32Test122, p35_e32Test124, p35_e32Test126, p35_e32Test128, p35_e32Test130, p35_e32Test132, p35_e32Test134, p35_e32Test136, p35_e32Test138, p35_e32Test140, p35_e32Test142, p35_e32Test144, p35_e32Test146, p35_e32Test148, p35_e32Test150, p35_e32Test152, p35_e32Test154, p35_e32Test156, p35_e32Test158, p35_e32Test160]

end Erdos151.Order67.Master
