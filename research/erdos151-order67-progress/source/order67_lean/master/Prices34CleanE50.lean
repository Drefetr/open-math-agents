import order67_lean.master.SevenCheck

/-! Integer prices for H = 34 at 50 ≤ E ≤ 52. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p34_clean50Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-1997856187033,0,83217124310,0,445016552566,0,0,[(10,489013617264)],[]⟩
 else ⟨0,0,0,0,469354287710,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-110004427135,63065135077,83217124310,0,146659228392,0,125384793760,[(10,7720796685)],[]⟩
 else (if j < 57 then ⟨0,0,-2290420705807,0,83404651342,0,410187361161,0,0,[(9,541632305487)],[]⟩
 else ⟨-1865059111990,0,0,0,392163066832,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-325596825062,0,-402568945908,63065135077,83217124310,0,152425827732,0,125384793760,[(9,6779159497)],[]⟩
 else ⟨0,-8711926716911,-2123986457186,0,83217124310,0,424570707246,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-8647883420523,0,24278518560,87206337762,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-9886353741663,-199466554909,63065135077,83217124310,0,146282259387,0,125384793760,[(9,8812663421)],[]⟩
 else ⟨-181390895238,0,-2582985224580,0,83217124310,0,367824245291,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-561402206869,0,0,58710476393,135321325638,0,0,0,0,[],[]⟩
 else ⟨-492031073683,0,-695133464682,63065135077,83217124310,0,169212662793,0,125384793760,[(8,5602113011)],[]⟩)
 else (if j < 117 then ⟨-17078904235,-9123160192475,-2416550975960,8539452117,83217124310,0,393833163585,0,0,[],[]⟩
 else (if j < 118 then ⟨-143907625682,-9596812501204,0,27327934822,135321325638,0,0,0,0,[],[]⟩
 else ⟨-325596825062,-10189457059604,-492031073683,63065135077,83217124310,0,149083236228,0,125384793760,[(8,7889804926)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-8710508857604,-2250116727339,4856832226,86924269274,0,403748518825,0,0,[],[]⟩
 else ⟨0,-8647883420523,0,24278518560,87206337762,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-9697416249254,-277677060790,61939972887,83217124310,0,146282259387,0,124259631571,[(8,10740077936)],[]⟩
 else (if j < 169 then ⟨-545009071048,0,-2875549743354,19159827445,83217124310,0,343340716611,0,0,[],[]⟩
 else ⟨-709458996090,0,0,31382541571,145982207452,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-709458996090,0,-959769719743,60272308705,83217124310,0,179233493322,0,0,[(9,4421408688)],[]⟩
 else ⟨-302500497573,-9534393668038,-2709115494733,17078904235,83217124310,0,346873109729,0,0,[],[]⟩)
 else (if j < 174 then ⟨-291964414904,-9632936948774,0,0,145982207452,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-525961733203,-10513458660323,-781858109598,62722949719,83559309668,0,160118174407,0,125384793760,[(7,7192108800)],[]⟩
 else ⟨-68413717231,-9166228072735,-2542681246113,17103429308,83217124310,0,361247263366,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-105587970793,-9395904805520,0,26396992698,117092440317,0,0,0,0,[],[]⟩
 else ⟨-325596825062,-10023022810983,-581493201458,63065135077,83217124310,0,146282259387,0,125384793760,[(7,9317777621)],[]⟩)
 else (if j < 181 then ⟨0,-8634948099017,-2376246997492,2299374525,90631414238,0,346870876169,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-14684353238022,0,0,83217124310,0,0,0,0,[],[]⟩
 else ⟨0,-9553485244422,-378390810459,63065135077,83217124310,0,146282259387,0,125384793760,[(7,8097765691)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-908627246857,0,-3168114262128,38319654889,83217124310,0,284872522547,0,0,[],[]⟩
 else ⟨-4495716628187,0,0,0,83217124310,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-990852209378,0,-1238370106660,58875895520,83217124310,0,206460866210,0,0,[(9,3242533284)],[]⟩
 else (if j < 229 then ⟨-691397904269,-10458202714157,-3001680013507,42558539401,83217124310,0,305121948311,0,0,[],[]⟩
 else ⟨-601526824939,-10214972110408,0,20090769568,114599665881,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-821263734835,-10909347819020,-1077160111230,63065135077,83217124310,0,182847934272,0,125384793760,[(9,3414152961)],[]⟩
 else ⟨-460317468838,-10084178599082,-2835245764886,43334650702,83217124310,0,319136937412,0,0,[],[]⟩)
 else (if j < 234 then ⟨-294426403021,-14717422277993,0,1861884248,83217124310,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-606159613815,-10488244930274,-859805665832,61564918824,83592178373,0,158152378929,0,124259631571,[(7,8075713319)],[]⟩
 else ⟨-158381956190,-9234338739653,-2668811516266,26396992698,83217124310,0,296311170890,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-52793985397,-12005106267091,0,0,83217124310,0,0,0,0,[],[]⟩
 else ⟨-411308412206,-10004416374152,-668142423759,62596317498,83404651342,0,151767519109,0,125103503213,[(7,6293120293)],[]⟩)
 else (if j < 241 then ⟨0,-8880774781216,-2502377267645,25868708256,83217124310,0,313840775376,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-10532132052827,0,0,83217124310,0,0,0,0,[],[]⟩
 else ⟨0,-9517385066990,-504521080612,63065135077,83217124310,0,146282259387,0,125384793760,[(6,8097765691)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1272245422667,0,-3537169291581,57479482334,83217124310,0,146282259387,0,119799141018,[(9,8097765691)],[]⟩
 else ⟨-1869983917070,0,0,0,83217124310,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-1113828253609,-11300446382714,-3404248959415,63065135077,83217124310,0,156881309514,0,125384793760,[],[]⟩
 else (if j < 288 then ⟨-1416330399740,-9913013411031,0,0,83217124310,0,0,0,0,[],[]⟩
 else ⟨-910725862610,-10909347819020,-3237814710795,63065135077,83217124310,0,159057651703,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-926306913318,-9521914847337,0,0,83217124310,0,0,0,0,[],[]⟩
 else ⟨-707623471611,-10518249255326,-3071380462174,63065135077,83217124310,0,146282259387,0,0,[(9,8097765691)],[]⟩)
 else (if j < 294 then ⟨-345358504170,-9130816283643,0,0,83217124310,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-707623471611,-10518249255326,-963519848006,63065135077,83217124310,0,149936823705,20138716658,125384793760,[(10,4443201373)],[]⟩
 else ⟨-412627018352,-9601588128381,-2794941786419,44731063887,83217124310,0,174236245905,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-178924255550,-8545164257090,0,0,83217124310,0,0,0,0,[],[]⟩
 else ⟨-357848511099,-9674924413138,-687081172251,44731063887,101551195499,0,146282259387,87661816164,125384793760,[(10,8097765691)],[]⟩)
 else (if j < 301 then ⟨0,-9231104677769,-2628507537798,44731063887,83217124310,0,209040526983,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-8130399341710,0,0,83217124310,0,0,0,0,[],[]⟩
 else ⟨0,-9224607892911,-520646923630,44731063887,101551195499,0,146282259387,251688985143,125384793760,[(10,8097765691)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨6063187897986,0,-4309484943722,154380025078,0,28972325027,146282259387,0,0,[(1,673722255007)],[]⟩
 else ⟨5652284140279,0,0,97253396225,0,83217124310,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5398373500455,-6067564480376,-4143050695101,154380025078,0,83217124310,468214156162,0,0,[],[]⟩
 else (if j < 344 then ⟨2756755405481,-1786546872248,0,0,70095670981,83217124310,0,0,0,[],[]⟩
 else ⟨5601475891454,-5598026913814,-3976616446480,154380025078,0,83217124310,371958919792,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨1402422155537,-1263504107476,0,6117723916,20013027933,83217124310,0,0,0,[],[]⟩
 else ⟨5804578282453,-5128489347253,-3810182197860,154380025078,0,83217124310,298573281386,0,0,[],[]⟩)
 else (if j < 352 then ⟨7099741907495,-6737057099277,0,20897465627,0,53304846341,0,0,0,[],[]⟩
 else (if j < 353 then ⟨6383556692362,-3696175292240,-3174292442062,95698086680,58681938397,83217124310,293138144602,0,0,[],[]⟩
 else ⟨6548281484843,-4748666232146,0,20897465627,0,83217124310,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6714715733463,-2936192827905,-2725845736987,58224033524,95968464522,83217124310,272367768934,0,0,[],[]⟩
 else ⟨6714715733463,-3115500143910,0,20897465627,0,83217124310,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-2703097432135,-2559411488366,58224033524,96155991553,83217124310,244930166866,0,0,[(3,6561874041)],[]⟩
 else (if j < 392 then ⟨0,-2011244668878,0,20897465627,0,83217124310,0,0,0,[],[]⟩
 else ⟨5896753649365,0,-4602049462495,154380025078,0,21089183143,763647339469,0,0,[(10,62599415609)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨5573125503999,0,0,70577660913,0,83217124310,0,0,0,[],[]⟩
 else (if j < 397 then ⟨6063187897986,-6144574568310,-4435615213875,154380025078,0,23380942041,527845253162,0,0,[(10,77748699322)],[]⟩
 else ⟨3070869981536,-2257853314196,0,0,20897465627,83217124310,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5850665965909,-5765691583448,-4269180965254,154380025078,0,49357462234,332587518981,0,0,[],[]⟩
 else (if j < 404 then ⟨2581240440317,-2147894705326,0,20897465627,0,83217124310,0,0,0,[],[]⟩
 else ⟨6051395301862,-4217984204284,-3563365178451,86957332805,67422692273,83217124310,289637001061,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨2663850643377,-1263504107476,0,6117723916,20013027933,83217124310,0,0,0,[],[]⟩
 else ⟨6107825123348,-4078459919126,-3543603499343,105291403994,49088621084,83217124310,248906255506,0,0,[],[]⟩)
 else (if j < 412 then ⟨6381847236222,-4518774953855,0,20897465627,0,83217124310,0,0,0,[],[]⟩
 else (if j < 413 then ⟨6473235278238,-3199770371379,-3111868042363,72128752949,82251272129,83217124310,274020079614,0,0,[],[]⟩
 else ⟨6548281484843,-3041360820725,0,20897465627,0,83217124310,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨6714715733463,-2702888090303,-2830298353855,53367201298,101012823780,83217124310,255835487973,0,0,[],[]⟩
 else ⟨6714715733463,-2040939982431,0,20897465627,0,83217124310,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-2333019581026,-2625107547715,43678061918,110701963160,83217124310,154383241857,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-970610109019,0,0,20897465627,83217124310,0,0,0,[],[]⟩
 else ⟨5896753649365,-6402893819643,-4728179732648,154380025078,0,15497800157,604467189174,0,0,[(10,72975889430)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨4121638084859,-2827556166853,0,0,20897465627,83217124310,0,0,0,[],[]⟩
 else ⟨6063187897986,-5976641312194,-4561745484028,154380025078,0,17789559055,280639152942,0,0,[(11,80113793766)],[]⟩)
 else (if j < 460 then ⟨3903257819288,-2717597557983,0,20897465627,0,83217124310,0,0,0,[],[]⟩
 else (if j < 461 then ⟨7007871376548,-3731091990340,-3637092298639,57098871335,97281153743,20081317954,158857458359,0,0,[(10,222014870664)],[]⟩
 else ⟨3809470577711,-2147894705326,0,20897465627,0,83217124310,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨6185755827890,-3421732569055,-3448882296442,52217514035,101037348853,83217124310,177154458844,0,0,[(10,253460878349)],[]⟩
 else ⟨6937436989698,-3957409149498,0,20897465627,0,51897075902,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨6351993875926,-2990149354763,-3297472828261,55973709145,89866863815,83217124310,234920741154,0,0,[(10,255502825155)],[]⟩
 else (if j < 472 then ⟨6381847236222,-2900647798092,0,20897465627,0,83217124310,0,0,0,[],[]⟩
 else ⟨6548281484843,-2599542006272,-3086356639489,44803224107,101037348853,83217124310,222302190510,0,0,[(10,267983638035)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨6548281484843,-2015157213111,0,20897465627,0,83217124310,0,0,0,[],[]⟩
 else ⟨6714715733463,-1738076310808,-2917672066489,0,145840572960,83217124310,179540282464,0,0,[],[]⟩)
 else (if j < 480 then ⟨6714715733463,-1026920377779,0,0,20897465627,83217124310,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-1555092465553,-2751237817868,0,154380025078,83217124310,221430067326,0,0,[(2,1565318851036)],[]⟩
 else ⟨0,-528249975085,0,0,20897465627,83217124310,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-2886760955083,-4042407828366,0,0,0,154380025078,0,0,[],[]⟩
 else ⟨4915027147072,-2785761235599,0,0,0,83217124310,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-2460508447635,-3875973579746,0,0,0,154380025078,0,0,[],[]⟩
 else (if j < 520 then ⟨4980859946658,-2216058382943,0,0,0,83217124310,0,0,0,[],[]⟩
 else ⟨0,-2034255940186,-3709539331125,0,0,0,154380025078,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨5795629645379,-1555166688776,0,0,0,37622703556,0,0,0,[],[]⟩
 else ⟨0,-1690116887921,-3543105082504,0,0,0,154380025078,0,0,[],[]⟩)
 else (if j < 528 then ⟨6215412987601,-2314006694731,0,0,0,83217124310,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-1368398668361,-3376670833883,0,0,0,154380025078,0,0,[],[]⟩
 else ⟨6381847236222,-1620434376516,0,0,0,83217124310,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-1007859456066,-3210236585263,0,0,0,154380025078,0,0,[],[]⟩
 else ⟨6548281484843,-1077472935329,0,0,0,83217124310,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-817056574013,-3043802336642,0,0,0,154380025078,0,0,[],[]⟩
 else (if j < 540 then ⟨6714715733463,-630643292283,0,0,0,83217124310,0,0,0,[],[]⟩
 else ⟨0,-653645259211,-2877368088021,0,0,0,154380025078,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-272790403554,0,0,0,83217124310,0,0,0,[],[]⟩
 else ⟨5340592144977,-8001562170375,0,223900213126,0,4315034185,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-2340736134782,-4002103849899,0,0,0,154380025078,0,0,[],[]⟩
 else (if j < 580 then ⟨7281979778696,-2140306831793,0,2031039989,0,6606793084,0,0,0,[],[]⟩
 else ⟨0,-1914483627333,-3835669601278,0,0,0,154380025078,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨7444610691011,-1555166688776,0,0,0,10151780496,0,0,0,[],[]⟩
 else ⟨0,-1523682639300,-3669235352657,0,0,0,154380025078,0,0,[],[]⟩)
 else (if j < 588 then ⟨6215412987601,-1598616428597,0,9813648344,0,83217124310,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-1201964419740,-3502801104037,0,0,0,154380025078,0,0,[],[]⟩
 else ⟨6617374796471,-899993019800,0,0,0,73403475967,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-841425207445,-3336366855416,0,0,0,154380025078,0,0,[],[]⟩
 else ⟨6548281484843,-602838818413,0,0,0,83217124310,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-653645259211,-3169932606795,0,0,0,154380025078,0,0,[],[]⟩
 else (if j < 600 then ⟨6714715733463,-309060704252,0,0,0,83217124310,0,0,0,[],[]⟩
 else ⟨0,-490233944408,-3003498358174,0,0,0,154380025078,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,0,81705657401,0,0,0,[],[]⟩
 else ⟨7895893801383,-1850770881320,0,0,0,1514061779,0,0,0,[],[⟨1,2,122,100940688280⟩]⟩)
 else (if j < 641 then ⟨0,-1794711314481,-3961799871431,0,0,0,154380025078,0,0,[],[]⟩
 else (if j < 644 then ⟨7692598289347,-1705146222696,0,0,0,0,0,0,0,[],[⟨2,1,286,75978647373⟩]⟩
 else ⟨0,-1368458807032,-3795365622810,0,0,0,154380025078,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨7680407828391,-1490058807920,0,0,0,18050088716,0,0,0,[],[⟨2,1,286,82843268559⟩]⟩
 else ⟨0,-1035530171120,-3628931374190,0,0,0,154380025078,0,0,[],[]⟩)
 else (if j < 652 then ⟨6335643345047,-661989888275,0,0,0,83217124310,0,0,0,[],[⟨2,1,286,13557261868⟩]⟩
 else (if j < 653 then ⟨0,-674990958825,-3462497125569,0,0,0,154380025078,0,0,[],[]⟩
 else ⟨6542713121548,-590311441837,0,0,0,83217124310,0,0,0,[],[⟨2,1,286,27102437828⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-490233944408,-3296062876948,0,0,0,154380025078,0,0,[],[]⟩
 else ⟨6524216408248,-193548772356,0,0,0,83217124310,0,0,0,[],[⟨2,1,286,13557261868⟩]⟩)
 else (if j < 661 then ⟨0,-326822629605,-3129628628327,0,0,0,154380025078,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-262492984802,0,0,0,83217124310,0,0,0,[],[⟨2,1,286,38820992735⟩]⟩
 else ⟨7682882161772,-1955492818471,0,0,0,0,0,0,0,[],[⟨1,1,162,195549281847⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨7725926930989,-1550556211672,0,0,123885533569,2229520212,0,0,0,[],[⟨1,1,162,67704472679⟩]⟩
 else ⟨7933612839785,-1162917158754,0,0,80342114494,4521279111,0,0,0,[],[⟨1,1,162,108956132854⟩]⟩)
 else (if j < 717 then ⟨6335275537911,-1174392141725,0,0,151551658970,83217124310,0,0,0,[],[]⟩
 else (if j < 721 then ⟨6331930626743,-824066959820,0,0,137042767551,78375245072,0,0,0,[],[]⟩
 else ⟨0,-576095848469,0,0,83049180269,59886156426,0,0,0,[],[⟨1,1,162,70190917029⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨7399035753293,-1953162816185,0,0,0,0,0,0,0,[],[⟨1,2,186,194966781276⟩]⟩
 else (if j < 769 then ⟨7308076957590,-2097260746800,0,1165001143,0,0,0,0,0,[],[⟨1,2,186,246272928536⟩]⟩
 else ⟨7466002263835,-1745976188737,0,0,0,0,0,0,0,[],[⟨1,2,186,248501547475⟩]⟩))
 else (if j < 777 then ⟨6760274317164,-1174392141725,0,0,0,0,0,0,0,[],[⟨1,2,186,234768783281⟩]⟩
 else (if j < 781 then ⟨6050031600852,-1368592981619,0,0,0,0,0,0,0,[],[⟨1,2,186,284851426328⟩]⟩
 else ⟨0,-1126809227655,0,0,0,6981616243,0,0,0,[],[⟨1,2,186,261215975400⟩]⟩))))))))

def p34_clean50 : Book := ⟨34,true,false,40020946776976,-63832183128550,16467354986069,-2107860614168,10200000000,737237763452205,83217124310,20897465627,⟨138,20,17,1,0,0,1,28⟩,p34_clean50Rates⟩
def p34_clean50Root : AcrossRates := ⟨8000000000,128651210829,4807546927399,-1527732397455,-2582775236914,5983027592406,1,52⟩

theorem p34_clean50_upper : weightedUpper p34_clean50 = -3111110416347 := by decide +kernel

theorem p34_clean50_private : PrivOK p34_clean50 := by
  have a : groups.all (fun p => (p34_clean50.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_clean50Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_clean50Test0 : p34_clean50Keys0.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_clean50Test2 : p34_clean50Keys2.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_clean50Test4 : p34_clean50Keys4.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_clean50Test6 : p34_clean50Keys6.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_clean50Test8 : p34_clean50Keys8.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_clean50Test10 : p34_clean50Keys10.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_clean50Test12 : p34_clean50Keys12.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_clean50Test14 : p34_clean50Keys14.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_clean50Test16 : p34_clean50Keys16.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_clean50Test18 : p34_clean50Keys18.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_clean50Test20 : p34_clean50Keys20.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_clean50Test22 : p34_clean50Keys22.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_clean50Test24 : p34_clean50Keys24.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_clean50Test26 : p34_clean50Keys26.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_clean50Test28 : p34_clean50Keys28.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_clean50Test30 : p34_clean50Keys30.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_clean50Test32 : p34_clean50Keys32.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_clean50Test34 : p34_clean50Keys34.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_clean50Test36 : p34_clean50Keys36.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_clean50Test38 : p34_clean50Keys38.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_clean50Test40 : p34_clean50Keys40.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_clean50Test42 : p34_clean50Keys42.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_clean50Test44 : p34_clean50Keys44.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_clean50Test46 : p34_clean50Keys46.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_clean50Test48 : p34_clean50Keys48.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_clean50Test50 : p34_clean50Keys50.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_clean50Test52 : p34_clean50Keys52.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_clean50Test54 : p34_clean50Keys54.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_clean50Test56 : p34_clean50Keys56.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_clean50Test58 : p34_clean50Keys58.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_clean50Test60 : p34_clean50Keys60.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_clean50Test62 : p34_clean50Keys62.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_clean50Test64 : p34_clean50Keys64.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_clean50Test66 : p34_clean50Keys66.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_clean50Test68 : p34_clean50Keys68.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_clean50Test70 : p34_clean50Keys70.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_clean50Test72 : p34_clean50Keys72.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_clean50Test74 : p34_clean50Keys74.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_clean50Test76 : p34_clean50Keys76.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_clean50Test78 : p34_clean50Keys78.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_clean50Test80 : p34_clean50Keys80.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_clean50Test82 : p34_clean50Keys82.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_clean50Test84 : p34_clean50Keys84.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_clean50Test86 : p34_clean50Keys86.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_clean50Test88 : p34_clean50Keys88.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_clean50Test90 : p34_clean50Keys90.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_clean50Test92 : p34_clean50Keys92.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_clean50Test94 : p34_clean50Keys94.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_clean50Test96 : p34_clean50Keys96.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_clean50Test98 : p34_clean50Keys98.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_clean50Test100 : p34_clean50Keys100.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_clean50Test102 : p34_clean50Keys102.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_clean50Test104 : p34_clean50Keys104.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_clean50Test106 : p34_clean50Keys106.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_clean50Test108 : p34_clean50Keys108.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_clean50Test110 : p34_clean50Keys110.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_clean50Test112 : p34_clean50Keys112.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_clean50Test114 : p34_clean50Keys114.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_clean50Test116 : p34_clean50Keys116.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_clean50Test118 : p34_clean50Keys118.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_clean50Test120 : p34_clean50Keys120.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_clean50Test122 : p34_clean50Keys122.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_clean50Test124 : p34_clean50Keys124.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_clean50Test126 : p34_clean50Keys126.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_clean50Test128 : p34_clean50Keys128.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_clean50Test130 : p34_clean50Keys130.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_clean50Test132 : p34_clean50Keys132.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_clean50Test134 : p34_clean50Keys134.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_clean50Test136 : p34_clean50Keys136.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_clean50Test138 : p34_clean50Keys138.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_clean50Test140 : p34_clean50Keys140.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_clean50Test142 : p34_clean50Keys142.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_clean50Test144 : p34_clean50Keys144.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_clean50Test146 : p34_clean50Keys146.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_clean50Test148 : p34_clean50Keys148.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_clean50Test150 : p34_clean50Keys150.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_clean50Test152 : p34_clean50Keys152.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_clean50Test154 : p34_clean50Keys154.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_clean50Test156 : p34_clean50Keys156.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_clean50Test158 : p34_clean50Keys158.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel
private def p34_clean50Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_clean50Test160 : p34_clean50Keys160.all (sevenTest true p34_clean50 p34_clean50Root) = true := by decide +kernel

theorem p34_clean50_checked : SevenChecked true p34_clean50 p34_clean50Root := by
  apply seven_of_test
  rw [show groups = p34_clean50Keys0 ++ p34_clean50Keys2 ++ p34_clean50Keys4 ++ p34_clean50Keys6 ++ p34_clean50Keys8 ++ p34_clean50Keys10 ++ p34_clean50Keys12 ++ p34_clean50Keys14 ++ p34_clean50Keys16 ++ p34_clean50Keys18 ++ p34_clean50Keys20 ++ p34_clean50Keys22 ++ p34_clean50Keys24 ++ p34_clean50Keys26 ++ p34_clean50Keys28 ++ p34_clean50Keys30 ++ p34_clean50Keys32 ++ p34_clean50Keys34 ++ p34_clean50Keys36 ++ p34_clean50Keys38 ++ p34_clean50Keys40 ++ p34_clean50Keys42 ++ p34_clean50Keys44 ++ p34_clean50Keys46 ++ p34_clean50Keys48 ++ p34_clean50Keys50 ++ p34_clean50Keys52 ++ p34_clean50Keys54 ++ p34_clean50Keys56 ++ p34_clean50Keys58 ++ p34_clean50Keys60 ++ p34_clean50Keys62 ++ p34_clean50Keys64 ++ p34_clean50Keys66 ++ p34_clean50Keys68 ++ p34_clean50Keys70 ++ p34_clean50Keys72 ++ p34_clean50Keys74 ++ p34_clean50Keys76 ++ p34_clean50Keys78 ++ p34_clean50Keys80 ++ p34_clean50Keys82 ++ p34_clean50Keys84 ++ p34_clean50Keys86 ++ p34_clean50Keys88 ++ p34_clean50Keys90 ++ p34_clean50Keys92 ++ p34_clean50Keys94 ++ p34_clean50Keys96 ++ p34_clean50Keys98 ++ p34_clean50Keys100 ++ p34_clean50Keys102 ++ p34_clean50Keys104 ++ p34_clean50Keys106 ++ p34_clean50Keys108 ++ p34_clean50Keys110 ++ p34_clean50Keys112 ++ p34_clean50Keys114 ++ p34_clean50Keys116 ++ p34_clean50Keys118 ++ p34_clean50Keys120 ++ p34_clean50Keys122 ++ p34_clean50Keys124 ++ p34_clean50Keys126 ++ p34_clean50Keys128 ++ p34_clean50Keys130 ++ p34_clean50Keys132 ++ p34_clean50Keys134 ++ p34_clean50Keys136 ++ p34_clean50Keys138 ++ p34_clean50Keys140 ++ p34_clean50Keys142 ++ p34_clean50Keys144 ++ p34_clean50Keys146 ++ p34_clean50Keys148 ++ p34_clean50Keys150 ++ p34_clean50Keys152 ++ p34_clean50Keys154 ++ p34_clean50Keys156 ++ p34_clean50Keys158 ++ p34_clean50Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_clean50Test0, p34_clean50Test2, p34_clean50Test4, p34_clean50Test6, p34_clean50Test8, p34_clean50Test10, p34_clean50Test12, p34_clean50Test14, p34_clean50Test16, p34_clean50Test18, p34_clean50Test20, p34_clean50Test22, p34_clean50Test24, p34_clean50Test26, p34_clean50Test28, p34_clean50Test30, p34_clean50Test32, p34_clean50Test34, p34_clean50Test36, p34_clean50Test38, p34_clean50Test40, p34_clean50Test42, p34_clean50Test44, p34_clean50Test46, p34_clean50Test48, p34_clean50Test50, p34_clean50Test52, p34_clean50Test54, p34_clean50Test56, p34_clean50Test58, p34_clean50Test60, p34_clean50Test62, p34_clean50Test64, p34_clean50Test66, p34_clean50Test68, p34_clean50Test70, p34_clean50Test72, p34_clean50Test74, p34_clean50Test76, p34_clean50Test78, p34_clean50Test80, p34_clean50Test82, p34_clean50Test84, p34_clean50Test86, p34_clean50Test88, p34_clean50Test90, p34_clean50Test92, p34_clean50Test94, p34_clean50Test96, p34_clean50Test98, p34_clean50Test100, p34_clean50Test102, p34_clean50Test104, p34_clean50Test106, p34_clean50Test108, p34_clean50Test110, p34_clean50Test112, p34_clean50Test114, p34_clean50Test116, p34_clean50Test118, p34_clean50Test120, p34_clean50Test122, p34_clean50Test124, p34_clean50Test126, p34_clean50Test128, p34_clean50Test130, p34_clean50Test132, p34_clean50Test134, p34_clean50Test136, p34_clean50Test138, p34_clean50Test140, p34_clean50Test142, p34_clean50Test144, p34_clean50Test146, p34_clean50Test148, p34_clean50Test150, p34_clean50Test152, p34_clean50Test154, p34_clean50Test156, p34_clean50Test158, p34_clean50Test160]

end Erdos151.Order67.Master
