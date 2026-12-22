import order67_lean.master.BareCheck

/-! Integer prices for H = 33 at 40 ≤ E ≤ 46. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_clean40Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-168297810432,0,8566143060,0,52799951544,0,0,[(10,51858960827)],[]⟩
 else ⟨0,0,0,0,59032839662,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,1323588077,8566143060,0,9993833570,0,7941528462,[(10,16611093048)],[]⟩
 else (if j < 57 then ⟨0,0,-188077272706,0,8566143060,0,51065434979,0,0,[(9,54002246012)],[]⟩
 else ⟨-5616108823272,0,0,0,8566143060,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-10588704616,0,-19779462274,1323588077,8566143060,0,10848810463,8367611507,0,[(9,15756116155)],[]⟩
 else ⟨0,-1040849568764,-170944986586,0,8566143060,0,51398098067,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-6182468523700,0,0,8566143060,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-1066547997943,-2855381020,1427690510,8566143060,0,9993833570,0,8566143060,[(9,16611093048)],[]⟩
 else ⟨-17132286120,0,-207856734979,0,8566143060,0,48612821283,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2285306847542,0,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨-26888171271,0,-39558924547,1219485644,8566143060,0,12626455046,9606401230,0,[(8,13978471572)],[]⟩)
 else (if j < 117 then ⟨0,-1076334176366,-190724448860,0,8566143060,0,48236955950,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-5168973395511,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨-11421524080,-1104887986565,-22843048160,1427690510,8566143060,0,10489137163,12648664302,8566143060,[(8,16115789455)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-2501555049554,-173592162740,0,8566143060,0,9993833570,0,0,[(9,16611093048)],[]⟩
 else ⟨0,-2883666547970,0,0,8566143060,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-1049415711824,-5710762040,1427690510,8566143060,0,9993833570,0,8566143060,[(8,16656099932)],[]⟩
 else (if j < 169 then ⟨-34264572239,0,-227636197253,0,8566143060,0,43238204988,0,0,[],[]⟩
 else ⟨-1175039522298,0,0,0,8566143060,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-43187637927,0,-59338386821,1115383211,8566143060,0,14321262517,15737234263,0,[(7,12283664102)],[]⟩
 else ⟨-17132286120,-1124598193583,-210503911133,0,8566143060,0,42509913382,0,0,[],[]⟩)
 else (if j < 174 then ⟨-17132286120,-4121213695083,0,0,8566143060,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-28553810199,-1156007384803,-42830715299,1427690510,8566143060,0,11541383639,22389335609,8566143060,[(7,15063542979)],[]⟩
 else ⟨0,-1060365036373,-193371625014,0,8566143060,0,43351650813,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2392918983875,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨-11421524080,-1088238743667,-25698429180,1427690510,8566143060,0,9993833570,16251037982,8566143060,[(7,16611093048)],[]⟩)
 else (if j < 181 then ⟨0,-1012295758564,-176239338894,0,8566143060,0,44223653173,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-1805399222726,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨0,-1032283425704,-8566143060,1427690510,8566143060,0,9993833570,0,8566143060,[(7,16713965925)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-51396858359,0,-247415659527,0,8566143060,0,32593576813,0,0,[],[]⟩
 else ⟨-619905859676,0,0,0,8566143060,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-59487104582,0,-79117849094,1011280778,8566143060,0,18524459238,10207346735,0,[(6,8080467380)],[]⟩
 else (if j < 229 then ⟨-34264572239,-2153621172546,-230283373407,0,8566143060,0,9993833570,0,0,[(9,16611093048)],[]⟩
 else ⟨-34264572239,-3039189422416,0,0,8566143060,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-45686096319,-1227713800328,-62818382439,1427690510,8566143060,0,9993833570,197210160818,0,[(6,41173906660)],[]⟩
 else ⟨-17132286120,-1124598193583,-213151087287,0,8566143060,0,31389337841,0,0,[],[]⟩)
 else (if j < 234 then ⟨-17132286120,-1885039133661,0,0,8566143060,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-28553810199,-1156007384803,-45686096319,1427690510,8566143060,0,10969780748,27006447959,8566143060,[(6,15635145870)],[]⟩
 else ⟨0,-1062339169255,-196018801168,0,8566143060,0,32776044582,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1488900846663,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨-11421524080,-1086269856472,-28553810199,1427690510,8566143060,0,10558848256,12500894799,8566143060,[(6,16046078362)],[]⟩)
 else (if j < 241 then ⟨0,-1011103448901,-178886515048,0,8566143060,0,35018522575,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-1282265560105,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨0,-1031091116040,-11421524080,1427690510,8566143060,0,10005851257,7327304585,8566143060,[(6,16599075361)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-79950668558,0,-268236146130,1427690510,8566143060,0,17933109990,0,0,[(9,8671816628)],[]⟩
 else ⟨-286825662103,0,0,0,8566143060,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-62818382439,-1307116653446,-251103860011,1427690510,8566143060,0,13564584698,0,0,[(9,13040341920)],[]⟩
 else (if j < 288 then ⟨-51396858359,-1922900577509,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨-45686096319,-1227713800328,-233971573891,1427690510,8566143060,0,12859033936,0,0,[(9,13745892682)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-145316418398,-1193449228089,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨-28553810199,-1156007384803,-216839287771,1427690510,8566143060,0,13846354146,0,0,[(9,12758572472)],[]⟩)
 else (if j < 294 then ⟨-71706415526,-1124598193583,0,0,8566143060,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-28553810199,-1156007384803,-48541477339,1427690510,8566143060,0,9993833570,115557541206,8566143060,[(10,16611093048)],[]⟩
 else ⟨0,-1064313302137,-198665977321,0,8566143060,0,12966128130,0,0,[(9,13638798489)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-1052891778057,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨-11421524080,-1084300969277,-31409191219,1427690510,8566143060,0,9993833570,107065968998,8566143060,[(10,16611093048)],[]⟩)
 else (if j < 301 then ⟨0,-1046186265864,-181533691202,0,8566143060,0,12546712501,0,0,[(9,14058214118)],[]⟩
 else (if j < 302 then ⟨0,-981185362532,0,0,8566143060,0,0,0,0,[],[]⟩
 else ⟨0,-1033065248922,-14276905100,1427690510,8566143060,0,9993833570,124198255118,8566143060,[(10,16611093048)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨682684518987,0,-547644277480,26604926618,0,2350186331,95450650754,0,0,[],[]⟩
 else ⟨162659482938,0,0,1427690510,0,8566143060,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨600361497441,-903451083833,-530511991360,26604926618,0,8566143060,65058160327,0,0,[],[]⟩
 else (if j < 344 then ⟨766732990849,-3441350611085,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else ⟨617493783560,-841872026189,-513379705241,26604926618,0,8566143060,38981731727,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨783865276969,-1606050164034,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else ⟨645544251263,-752997514586,-485329237538,25240153920,1364772698,8566143060,17973973451,0,0,[(9,8630953167)],[]⟩)
 else (if j < 352 then ⟨800997563088,-931321151680,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else (if j < 353 then ⟨746111411905,-482831270635,-384762076895,14810794605,11794132013,8566143060,25096058817,0,0,[(9,1508867801)],[]⟩
 else ⟨818129849208,-588718254665,0,1427690510,0,8566143060,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨771386075229,-407781883028,-359487413572,13792997455,11923937037,8566143060,20302572527,0,0,[(2,7531278415)],[]⟩
 else ⟨835262135328,-382703602008,0,1427690510,0,8566143060,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-289473320396,-316027225601,9108622436,17065805784,8566143060,19072817011,0,0,[(3,46681887253),(10,15305138030)],[]⟩
 else (if j < 392 then ⟨0,-228983071530,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else ⟨665552232867,0,-567631944619,26604926618,0,0,120548676069,0,0,[(10,738880904)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨332390697122,0,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else (if j < 397 then ⟨682684518987,-945168309962,-550499658500,26604926618,0,2171725017,90176530159,0,0,[(10,3307503455)],[]⟩
 else ⟨723431513858,-2904273261910,0,7969988228,0,8566143060,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨597506116421,-886318797713,-533367372380,26604926618,0,8566143060,54077170819,0,0,[],[]⟩
 else (if j < 404 then ⟨766732990849,-1369107591662,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else ⟨625556584124,-797444286111,-505316904677,25240153920,1364772698,8566143060,20452808409,0,0,[(10,10356953921)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨783865276969,-846988300103,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else ⟨734266121969,-506922099151,-396607366831,13792997455,12811929164,8566143060,20319797255,0,0,[(10,21214611638)],[]⟩)
 else (if j < 412 then ⟨800997563088,-554707006820,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else (if j < 413 then ⟨751398408089,-451449824409,-379475080712,13792997455,12811929164,8566143060,15227387178,0,0,[(10,22063768859)],[]⟩
 else ⟨818129849208,-368747518180,0,1427690510,0,8566143060,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨801447890178,-326668182255,-335806687874,9004520003,17221959433,8566143060,19344561809,0,0,[(9,7260364809)],[]⟩
 else ⟨835262135328,-228397097046,0,1427690510,0,8566143060,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-155365612441,-320188190483,568735849,26036190770,8566143060,28695572334,0,0,[(10,27390271607)],[]⟩
 else (if j < 452 then ⟨0,-127823285917,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else ⟨665552232867,-989615081487,-570487325639,26604926618,0,1993263703,127289501436,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨854549004659,-2344575970345,0,2980330144,0,1993263703,0,0,0,[],[]⟩
 else ⟨682684518987,-930765569238,-553355039520,26604926618,0,1993263703,67592189997,0,0,[],[]⟩)
 else (if j < 460 then ⟨884102407853,-981489335634,0,1427690510,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨605568916984,-841891057635,-525304571817,25240153920,1364772698,8566143060,28980349737,0,0,[],[]⟩
 else ⟨897578945208,-664800997359,0,1427690510,0,2023845342,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨732644828999,-505452935252,-402820253344,11497200683,15107725935,8566143060,32274562211,0,0,[],[]⟩
 else ⟨783865276969,-507457368137,0,1427690510,0,8566143060,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨765329044579,-430432781680,-374024020129,9553209501,17051717117,8566143060,9993833570,0,0,[(9,16611093048)],[]⟩
 else (if j < 472 then ⟨800997563088,-341538519904,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else ⟨782461330698,-374960506939,-356891734010,9553209501,17051717117,8566143060,15023053924,0,0,[(9,11581872695)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨818129849208,-222100360523,0,1427690510,0,8566143060,0,0,0,[],[]⟩
 else ⟨812591053674,-185743299184,-339759447890,0,26604926618,8566143060,27364878230,0,0,[],[]⟩)
 else (if j < 480 then ⟨246965805552,-27454539106,0,0,1427690510,8566143060,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-162856742042,-321321577909,2512050571,23662377649,8566143060,58707049636,0,0,[(9,24261997262)],[]⟩
 else ⟨0,-42821160588,0,0,1427690510,8566143060,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-406695979228,-443894756900,0,0,0,26604926618,0,0,[],[]⟩
 else ⟨272566741717,-2146427344713,0,75728113012,0,1814802389,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-347219439529,-426762470781,0,0,0,26604926618,0,0,[],[]⟩
 else (if j < 520 then ⟨873108981289,-570938866864,0,2801868831,0,1814802389,0,0,0,[],[]⟩
 else ⟨0,-291926540762,-409630184661,0,0,0,26604926618,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨904490258865,-366498334156,0,1020744898,0,1616899730,0,0,0,[],[]⟩
 else ⟨0,-236633641994,-392497898541,0,0,0,26604926618,0,0,[],[]⟩)
 else (if j < 528 then ⟨783865276969,-278040379778,0,0,0,8566143060,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-181340743226,-375365612422,0,0,0,26604926618,0,0,[],[]⟩
 else ⟨800997563088,-188677504310,0,0,0,8566143060,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-136163153471,-358233326302,0,0,0,26604926618,0,0,[],[]⟩
 else ⟨818129849208,-112710655640,0,0,0,8566143060,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-95983683585,-341101040182,0,0,0,26604926618,0,0,[],[]⟩
 else (if j < 540 then ⟨643278867319,-27454539106,0,0,0,8566143060,0,0,0,[],[]⟩
 else ⟨0,-68529144479,-323968754063,0,0,0,26604926618,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,8566143060,0,0,0,[],[]⟩
 else ⟨511367850875,-1430024017240,0,45877974367,5893096201,1636341076,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-330087153410,-429409646935,0,0,0,26604926618,0,0,[],[]⟩
 else (if j < 580 then ⟨874536671799,-331158445387,0,2623407517,7808697308,1636341076,0,0,0,[],[]⟩
 else ⟨0,-274794254642,-412277360815,0,0,0,26604926618,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨900551810121,-223397396283,0,0,17463786765,1875202096,0,0,0,[],[]⟩
 else ⟨0,-219501355874,-395145074695,0,0,0,26604926618,0,0,[],[]⟩)
 else (if j < 588 then ⟨899355810941,-168104497515,0,0,14850307707,2791616361,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-164208457106,-378012788575,0,0,0,26604926618,0,0,[],[]⟩
 else ⟨822424795246,-159398638148,0,726627595,16552682576,7349455933,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-119030867352,-360880502456,0,0,0,26604926618,0,0,[],[]⟩
 else ⟨818129849208,-96935681666,0,0,13218245137,8566143060,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-78851397465,-343748216336,0,0,0,26604926618,0,0,[],[]⟩
 else (if j < 600 then ⟨749431670876,-44273549793,0,0,13670505707,8466269189,0,0,0,[],[]⟩
 else ⟨0,-51396858359,-326615930216,0,0,0,26604926618,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-12724930780,0,0,11523591883,8566143060,0,0,0,[],[]⟩
 else ⟨994517412162,-256025271274,0,0,0,475896837,0,0,0,[],[⟨1,2,122,16498913371⟩]⟩)
 else (if j < 641 then ⟨0,-257661968522,-414924536969,0,0,0,26604926618,0,0,[],[]⟩
 else (if j < 644 then ⟨948050077322,-239021385086,0,0,0,306232329,0,0,0,[],[⟨2,1,286,11797953090⟩]⟩
 else ⟨0,-202369069754,-397792250849,0,0,0,26604926618,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨957806299602,-166638734626,0,0,0,1127212649,0,0,0,[],[⟨2,1,286,9339265143⟩]⟩
 else ⟨0,-147076170986,-380659964729,0,0,0,26604926618,0,0,[],[]⟩)
 else (if j < 652 then ⟨821146175242,-143412831052,0,0,0,8566143060,0,0,0,[],[⟨2,1,286,7667997724⟩]⟩
 else (if j < 653 then ⟨0,-101898581232,-363527678610,0,0,0,26604926618,0,0,[],[]⟩
 else ⟨868510294182,-95608554034,0,0,0,7127007902,0,0,0,[],[⟨3,1,432,473048714⟩,⟨2,1,286,7677992232⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-61719111346,-346395392490,0,0,0,26604926618,0,0,[],[]⟩
 else ⟨787484531941,-74774427349,0,0,11274670603,8566143060,0,0,0,[],[⟨2,1,286,3054285464⟩]⟩)
 else (if j < 661 then ⟨0,-34264572239,-329263106370,0,0,0,26604926618,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-53067097556,0,0,0,8566143060,0,0,0,[],[⟨2,1,286,9540153162⟩]⟩
 else ⟨960460495070,-239021385086,0,0,0,0,0,0,0,[],[⟨1,1,162,23902138509⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨977592781190,-195939486270,0,0,0,0,0,0,0,[],[⟨1,1,162,23902138509⟩]⟩
 else ⟨963222872184,-143412831052,0,0,14766653965,984443598,0,0,0,[],[⟨1,1,162,8151040946⟩]⟩)
 else (if j < 717 then ⟨854598185199,-95608554034,0,0,15967544772,5207632626,0,0,0,[],[⟨1,1,162,2726961110⟩]⟩
 else (if j < 721 then ⟨823444590385,-126810878948,0,0,22223385762,8566143060,0,0,0,[],[]⟩
 else ⟨0,-79653593474,0,0,15167489067,7201370362,0,0,0,[],[⟨1,2,156,7055896695⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨909800837033,-359938439568,0,0,0,0,0,0,0,[],[⟨1,2,186,35853207763⟩]⟩
 else (if j < 769 then ⟨903843810378,-356190329096,0,0,0,0,0,0,0,[],[⟨1,2,186,39701426559⟩]⟩
 else ⟨942316356104,-279560189467,0,0,0,0,0,0,0,[],[⟨1,2,186,36144716624⟩]⟩))
 else (if j < 777 then ⟨894727191778,-245142299611,0,0,0,0,0,0,0,[],[⟨1,2,186,38855513066⟩]⟩
 else (if j < 781 then ⟨924649571346,-275015655798,0,7599957004,0,0,0,0,0,[],[⟨1,2,186,32293584828⟩]⟩
 else ⟨0,-128184071955,0,0,0,0,0,0,0,[],[⟨1,2,186,32652621741⟩]⟩))))))))

def p33_clean40 : Book := ⟨33,true,false,5792395456138,-7792334835359,1419291751201,-168297810432,5149583154,66016265283333,8566143060,1427690510,⟨94,15,16,1,0,0,0,0⟩,p33_clean40Rates⟩
def p33_clean40Root : AcrossRates := ⟨8000000000,12672247779,500095128189,-142717145960,-269019957771,616806891683,6,46⟩

theorem p33_clean40_upper : weightedUpper p33_clean40 = -3849130903446 := by decide +kernel

theorem p33_clean40_private : PrivOK p33_clean40 := by
  have a : groups.all (fun p => (p33_clean40.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_clean40Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_clean40Test0 : p33_clean40Keys0.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_clean40Test2 : p33_clean40Keys2.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_clean40Test4 : p33_clean40Keys4.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_clean40Test6 : p33_clean40Keys6.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_clean40Test8 : p33_clean40Keys8.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_clean40Test10 : p33_clean40Keys10.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_clean40Test12 : p33_clean40Keys12.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_clean40Test14 : p33_clean40Keys14.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_clean40Test16 : p33_clean40Keys16.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_clean40Test18 : p33_clean40Keys18.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_clean40Test20 : p33_clean40Keys20.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_clean40Test22 : p33_clean40Keys22.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_clean40Test24 : p33_clean40Keys24.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_clean40Test26 : p33_clean40Keys26.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_clean40Test28 : p33_clean40Keys28.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_clean40Test30 : p33_clean40Keys30.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_clean40Test32 : p33_clean40Keys32.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_clean40Test34 : p33_clean40Keys34.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_clean40Test36 : p33_clean40Keys36.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_clean40Test38 : p33_clean40Keys38.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_clean40Test40 : p33_clean40Keys40.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_clean40Test42 : p33_clean40Keys42.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_clean40Test44 : p33_clean40Keys44.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_clean40Test46 : p33_clean40Keys46.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_clean40Test48 : p33_clean40Keys48.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_clean40Test50 : p33_clean40Keys50.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_clean40Test52 : p33_clean40Keys52.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_clean40Test54 : p33_clean40Keys54.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_clean40Test56 : p33_clean40Keys56.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_clean40Test58 : p33_clean40Keys58.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_clean40Test60 : p33_clean40Keys60.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_clean40Test62 : p33_clean40Keys62.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_clean40Test64 : p33_clean40Keys64.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_clean40Test66 : p33_clean40Keys66.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_clean40Test68 : p33_clean40Keys68.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_clean40Test70 : p33_clean40Keys70.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_clean40Test72 : p33_clean40Keys72.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_clean40Test74 : p33_clean40Keys74.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_clean40Test76 : p33_clean40Keys76.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_clean40Test78 : p33_clean40Keys78.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_clean40Test80 : p33_clean40Keys80.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_clean40Test82 : p33_clean40Keys82.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_clean40Test84 : p33_clean40Keys84.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_clean40Test86 : p33_clean40Keys86.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_clean40Test88 : p33_clean40Keys88.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_clean40Test90 : p33_clean40Keys90.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_clean40Test92 : p33_clean40Keys92.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_clean40Test94 : p33_clean40Keys94.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_clean40Test96 : p33_clean40Keys96.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_clean40Test98 : p33_clean40Keys98.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_clean40Test100 : p33_clean40Keys100.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_clean40Test102 : p33_clean40Keys102.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_clean40Test104 : p33_clean40Keys104.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_clean40Test106 : p33_clean40Keys106.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_clean40Test108 : p33_clean40Keys108.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_clean40Test110 : p33_clean40Keys110.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_clean40Test112 : p33_clean40Keys112.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_clean40Test114 : p33_clean40Keys114.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_clean40Test116 : p33_clean40Keys116.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_clean40Test118 : p33_clean40Keys118.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_clean40Test120 : p33_clean40Keys120.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_clean40Test122 : p33_clean40Keys122.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_clean40Test124 : p33_clean40Keys124.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_clean40Test126 : p33_clean40Keys126.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_clean40Test128 : p33_clean40Keys128.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_clean40Test130 : p33_clean40Keys130.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_clean40Test132 : p33_clean40Keys132.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_clean40Test134 : p33_clean40Keys134.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_clean40Test136 : p33_clean40Keys136.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_clean40Test138 : p33_clean40Keys138.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_clean40Test140 : p33_clean40Keys140.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_clean40Test142 : p33_clean40Keys142.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_clean40Test144 : p33_clean40Keys144.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_clean40Test146 : p33_clean40Keys146.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_clean40Test148 : p33_clean40Keys148.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_clean40Test150 : p33_clean40Keys150.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_clean40Test152 : p33_clean40Keys152.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_clean40Test154 : p33_clean40Keys154.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_clean40Test156 : p33_clean40Keys156.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_clean40Test158 : p33_clean40Keys158.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel
private def p33_clean40Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_clean40Test160 : p33_clean40Keys160.all (bareTest p33_clean40 p33_clean40Root) = true := by decide +kernel

theorem p33_clean40_checked : BareChecked p33_clean40 p33_clean40Root := by
  apply bare_of_test
  rw [show groups = p33_clean40Keys0 ++ p33_clean40Keys2 ++ p33_clean40Keys4 ++ p33_clean40Keys6 ++ p33_clean40Keys8 ++ p33_clean40Keys10 ++ p33_clean40Keys12 ++ p33_clean40Keys14 ++ p33_clean40Keys16 ++ p33_clean40Keys18 ++ p33_clean40Keys20 ++ p33_clean40Keys22 ++ p33_clean40Keys24 ++ p33_clean40Keys26 ++ p33_clean40Keys28 ++ p33_clean40Keys30 ++ p33_clean40Keys32 ++ p33_clean40Keys34 ++ p33_clean40Keys36 ++ p33_clean40Keys38 ++ p33_clean40Keys40 ++ p33_clean40Keys42 ++ p33_clean40Keys44 ++ p33_clean40Keys46 ++ p33_clean40Keys48 ++ p33_clean40Keys50 ++ p33_clean40Keys52 ++ p33_clean40Keys54 ++ p33_clean40Keys56 ++ p33_clean40Keys58 ++ p33_clean40Keys60 ++ p33_clean40Keys62 ++ p33_clean40Keys64 ++ p33_clean40Keys66 ++ p33_clean40Keys68 ++ p33_clean40Keys70 ++ p33_clean40Keys72 ++ p33_clean40Keys74 ++ p33_clean40Keys76 ++ p33_clean40Keys78 ++ p33_clean40Keys80 ++ p33_clean40Keys82 ++ p33_clean40Keys84 ++ p33_clean40Keys86 ++ p33_clean40Keys88 ++ p33_clean40Keys90 ++ p33_clean40Keys92 ++ p33_clean40Keys94 ++ p33_clean40Keys96 ++ p33_clean40Keys98 ++ p33_clean40Keys100 ++ p33_clean40Keys102 ++ p33_clean40Keys104 ++ p33_clean40Keys106 ++ p33_clean40Keys108 ++ p33_clean40Keys110 ++ p33_clean40Keys112 ++ p33_clean40Keys114 ++ p33_clean40Keys116 ++ p33_clean40Keys118 ++ p33_clean40Keys120 ++ p33_clean40Keys122 ++ p33_clean40Keys124 ++ p33_clean40Keys126 ++ p33_clean40Keys128 ++ p33_clean40Keys130 ++ p33_clean40Keys132 ++ p33_clean40Keys134 ++ p33_clean40Keys136 ++ p33_clean40Keys138 ++ p33_clean40Keys140 ++ p33_clean40Keys142 ++ p33_clean40Keys144 ++ p33_clean40Keys146 ++ p33_clean40Keys148 ++ p33_clean40Keys150 ++ p33_clean40Keys152 ++ p33_clean40Keys154 ++ p33_clean40Keys156 ++ p33_clean40Keys158 ++ p33_clean40Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_clean40Test0, p33_clean40Test2, p33_clean40Test4, p33_clean40Test6, p33_clean40Test8, p33_clean40Test10, p33_clean40Test12, p33_clean40Test14, p33_clean40Test16, p33_clean40Test18, p33_clean40Test20, p33_clean40Test22, p33_clean40Test24, p33_clean40Test26, p33_clean40Test28, p33_clean40Test30, p33_clean40Test32, p33_clean40Test34, p33_clean40Test36, p33_clean40Test38, p33_clean40Test40, p33_clean40Test42, p33_clean40Test44, p33_clean40Test46, p33_clean40Test48, p33_clean40Test50, p33_clean40Test52, p33_clean40Test54, p33_clean40Test56, p33_clean40Test58, p33_clean40Test60, p33_clean40Test62, p33_clean40Test64, p33_clean40Test66, p33_clean40Test68, p33_clean40Test70, p33_clean40Test72, p33_clean40Test74, p33_clean40Test76, p33_clean40Test78, p33_clean40Test80, p33_clean40Test82, p33_clean40Test84, p33_clean40Test86, p33_clean40Test88, p33_clean40Test90, p33_clean40Test92, p33_clean40Test94, p33_clean40Test96, p33_clean40Test98, p33_clean40Test100, p33_clean40Test102, p33_clean40Test104, p33_clean40Test106, p33_clean40Test108, p33_clean40Test110, p33_clean40Test112, p33_clean40Test114, p33_clean40Test116, p33_clean40Test118, p33_clean40Test120, p33_clean40Test122, p33_clean40Test124, p33_clean40Test126, p33_clean40Test128, p33_clean40Test130, p33_clean40Test132, p33_clean40Test134, p33_clean40Test136, p33_clean40Test138, p33_clean40Test140, p33_clean40Test142, p33_clean40Test144, p33_clean40Test146, p33_clean40Test148, p33_clean40Test150, p33_clean40Test152, p33_clean40Test154, p33_clean40Test156, p33_clean40Test158, p33_clean40Test160]

end Erdos151.Order67.Master
