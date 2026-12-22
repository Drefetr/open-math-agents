import order67_lean.master.SevenCheck

/-! Integer prices for H = 35 at 42 ≤ E ≤ 44. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p35_clean42Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-368863758844,0,61612294025,0,467467403061,0,0,[],[]⟩
 else ⟨0,0,0,0,415321482621,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-3039992597,9450256126,61612294025,0,71881009696,0,56701536753,[(10,123977840898)],[]⟩
 else (if j < 57 then ⟨0,0,-510988859145,2124534370,61612294025,0,477434850516,0,0,[],[]⟩
 else ⟨-174077802136,0,0,8865642165,98390636764,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-26964431179,0,-140955872379,8865642165,61612294025,0,71881009696,0,0,[(9,114523988696)],[]⟩
 else ⟨0,-7602639414068,-387764271095,0,62298881485,0,467708436435,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-7417255809606,0,0,82699632230,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-7951242228727,-28020490042,10268715671,61612294025,0,71881009696,0,61612294025,[(9,131367262329)],[]⟩
 else ⟨-127473656790,0,-653113959446,2124534370,61612294025,0,475804070664,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-168120676525,0,0,11107099327,61612294025,0,0,0,0,[],[]⟩
 else ⟨-152567323293,0,-281210208005,8514873788,61612294025,0,115902677169,0,0,[(8,101167549985)],[]⟩)
 else (if j < 117 then ⟨-4249068740,-7893092652741,-529889371396,0,63736828395,0,463944002770,0,0,[],[]⟩
 else (if j < 118 then ⟨-17731284329,-7891840340123,0,2358379954,68119556235,0,0,0,0,[],[]⟩
 else ⟨-30745808750,-8083887711622,-158687156708,8865642165,61612294025,0,91537249521,0,0,[(8,123896721353)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-7504131974589,-406664783346,1373174921,61612294025,0,464256181494,0,0,[],[]⟩
 else ⟨0,-7332906456785,0,0,61612294025,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-7682042789593,-44816392033,10268715671,61612294025,0,72917887465,0,61612294025,[(8,140808654003)],[]⟩
 else (if j < 169 then ⟨-264180460429,0,-795239059747,0,63853751187,0,452548164592,0,0,[],[]⟩
 else ⟨-487871110949,0,0,8865642165,109614658883,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-268663374753,0,-423335308306,2241457162,61612294025,0,112932300878,0,0,[(6,114099673027)],[]⟩
 else ⟨-131722725530,-8368833816210,-672014471697,1890688786,61612294025,0,442874240140,0,0,[],[]⟩)
 else (if j < 174 then ⟨-145906477872,-8432116501942,0,2358379954,68236479027,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-155881009696,-8506848981980,-300110720256,8164105411,61612294025,0,107987240235,0,0,[(7,112431716769)],[]⟩
 else ⟨-8498137480,-7829493036729,-548789883647,1890688786,61612294025,0,441724814512,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-24084963328,-7900492626745,0,2709148331,68236479027,0,0,0,0,[],[]⟩
 else ⟨-37333333333,-7993231216780,-179224588050,9333333333,61612294025,0,85755769690,0,0,[(7,133352411032)],[]⟩)
 else (if j < 181 then ⟨0,-7406313866638,-425565295597,1615575542,62425340880,0,448837609032,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-7332906456785,0,0,61612294025,0,0,0,0,[],[]⟩
 else ⟨0,-7558818201543,-61612294025,10268715671,61612294025,0,71881009696,0,61612294025,[(7,152947586157)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-469459871437,0,-937364160048,0,61612294025,0,392829693008,0,0,[],[]⟩
 else ⟨-1010240128150,0,0,0,168373354692,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-469459871437,0,-565460408607,0,61612294025,0,154715337460,0,0,[(6,82557387504)],[]⟩
 else (if j < 229 then ⟨-272678597909,-8731200482877,-814139571998,1890688786,61963062401,0,386075921013,0,0,[],[]⟩
 else ⟨-286160813498,-8785129345234,0,1890688786,68704170196,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-312002785872,-8875155326490,-442235820557,8561642905,61612294025,0,144934051549,0,0,[(6,92590731626)],[]⟩
 else ⟨-149454009859,-8327238662928,-690914983948,0,61612294025,0,368111990927,0,0,[],[]⟩)
 else (if j < 234 then ⟨-175483058700,-8487214592221,0,2709148331,74159127277,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-176574338094,-8517995621502,-319011232507,8670770844,61612294025,0,101759089534,0,0,[(6,123761522112)],[]⟩
 else ⟨-26229421809,-7832299183741,-567690395898,1890688786,61963062401,0,384748640284,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-29503259990,-7856852970100,0,2709148331,62781521947,0,0,0,0,[],[]⟩
 else ⟨-56000000000,-7993231216780,-199762019392,9333333333,61612294025,0,80449605418,0,0,[(6,146895379607)],[]⟩)
 else (if j < 241 then ⟨0,-7367236037164,-444465807848,0,61612294025,0,399122226421,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-7353993794990,0,0,66884128576,0,0,0,0,[],[]⟩
 else ⟨0,-7558818201543,-82149725367,10268715671,61612294025,0,71881009696,0,61612294025,[(6,169665477303)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-706420473533,0,-1079489260348,0,61612294025,0,258995127465,0,0,[],[]⟩
 else ⟨-706420473533,0,0,0,61612294025,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-487191155766,-9186390217031,-956264672299,0,61612294025,0,240443353514,0,0,[],[]⟩
 else (if j < 288 then ⟨-487191155766,-9046359702236,0,0,61612294025,0,0,0,0,[],[]⟩
 else ⟨-290409882238,-8686799182582,-833040084249,0,61612294025,0,235093855223,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-1352317780780,-8686799182582,0,0,61612294025,0,0,0,0,[],[]⟩
 else ⟨-167185294188,-8327238662928,-709815496199,0,61612294025,0,231344786534,0,0,[],[]⟩)
 else (if j < 294 then ⟨-755414622098,-8327238662928,0,0,61612294025,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-197891254717,-8532571996261,-343524038783,9333333333,61612294025,0,82347918756,388246496108,0,[(10,104057079636)],[]⟩
 else ⟨-43960706138,-7787897883446,-586590908149,0,61612294025,0,263119038508,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-418947224667,-7787897883446,0,0,61612294025,0,0,0,0,[],[]⟩
 else ⟨-82149725367,-8013809628204,-225911744758,10268715671,61612294025,0,71881009696,356295000535,61612294025,[(10,114523988696)],[]⟩)
 else (if j < 301 then ⟨0,-7388865476702,-463366320099,0,61612294025,0,299207717516,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-7332906456785,0,0,61612294025,0,0,0,0,[],[]⟩
 else ⟨0,-7525144437394,-91462568658,8397950996,63483058700,0,71881009696,212970840938,50387705975,[(10,114523988696)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨6424072834058,0,-2216580512620,36588835310,122248776768,3497438745,71881009696,0,0,[(1,730420703110)],[]⟩
 else ⟨6590259487305,0,0,4031821989,225965337346,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5444895726015,-3738632632015,-2228418437123,53403444417,133001553975,61612294025,526007992695,0,0,[(10,92858887047)],[]⟩
 else (if j < 344 then ⟨5823290494155,-1609751598132,0,0,79394265291,53373244501,0,0,0,[],[]⟩
 else ⟨5638096123597,-3044904863531,-1968494417430,36316015461,133001553975,61612294025,408316412812,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨6360540061057,-1797094472228,0,1369245362,180173708219,32479451172,0,0,0,[],[]⟩
 else ⟨5793664043668,-2695141036955,-1845269829380,28636705884,148360173130,61612294025,358021251844,0,0,[],[]⟩)
 else (if j < 352 then ⟨6188491134800,-1293339111540,0,0,153647734440,47598280645,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5918514725429,-2365535496524,-1722045241330,28636705884,148360173130,61612294025,341054251802,0,0,[],[]⟩
 else ⟨6179805997698,-858646249650,0,3802221311,131853266652,53514627326,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6012648168878,-2097364432715,-1598820653280,36316015461,133001553975,61612294025,333999235878,0,0,[],[]⟩
 else ⟨6287692075758,-474254992650,0,7232472611,111125962964,53676807251,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-1767758892284,-1475596065230,36316015461,133001553975,61612294025,331250933123,0,0,[(3,19323025679),(10,145537749413)],[]⟩
 else (if j < 392 then ⟨0,-18452733569,0,0,94414324892,55279973253,0,0,0,[],[]⟩
 else ⟨6424860222845,0,-2357068693830,21087338205,0,0,301444633634,0,0,[(10,47427954932)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨6308648036139,0,0,0,241043610050,8751907175,0,0,0,[],[]⟩
 else (if j < 397 then ⟨6267496919419,-3140281732687,-2233844105780,15815503654,161765989321,21595730865,587663257861,0,0,[(10,80468206352)],[]⟩
 else ⟨6001980764340,-2623183383092,0,4594475400,176888395588,37115744270,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨6755658751766,-2421054830458,-2110619517731,0,177581492975,6593274067,434081973722,0,0,[],[]⟩
 else (if j < 404 then ⟨5815211330652,-1609751598132,0,0,79151864670,53615645122,0,0,0,[],[]⟩
 else ⟨5598467330156,-3245362432690,-2119885140805,52740881928,133664116464,60147202850,502918676943,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨6167326586914,-1709399153942,0,0,164643550962,42252416397,0,0,0,[],[]⟩
 else ⟨5707057074811,-2961911363867,-1996660552755,52740881928,133664116464,60960249705,447927953946,0,0,[],[]⟩)
 else (if j < 412 then ⟨6358791792663,-1078681558963,0,0,140858569629,38921690198,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5916063059627,-2243090393755,-1740945753581,28441834563,149139658412,61612294025,386067133588,0,0,[],[]⟩
 else ⟨6098213256348,-863203586702,0,5847205454,122287126331,57023710011,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨6057174678492,-1908606572193,-1617721165531,28441834563,149139658412,60799247170,393312099857,0,0,[(10,155890229584)],[]⟩
 else ⟨6206078463452,-445325102206,0,7232472611,99974367292,57595930312,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-1477092701438,-1494496577481,35497555916,107822818660,61612294025,343489694264,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-58896470774,0,2323161785,87395416660,61612294025,0,0,0,[],[]⟩
 else ⟨5819196251917,-3306491935944,-2375969206081,7849635265,161128623687,39199846276,224296874793,0,0,[(1,778681722033)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨6424860222845,-2858226975139,0,5945808307,186509257291,9297413121,0,0,0,[],[]⟩
 else ⟨6590259487305,-2937732476564,-2252744618031,15815503654,154463392550,3497438745,298520590185,0,0,[(1,777979174154)],[]⟩)
 else (if j < 460 then ⟨6590259487305,-2288242428918,0,2417265091,185735349181,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨6755658751766,-2343621183853,-2140429944143,0,183621064017,6431716512,527717666810,0,0,[(10,87842383698)],[]⟩
 else ⟨6088841160381,-1999036482900,0,186491267,159720771421,39735297828,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5933668152843,-2857344005609,-2086206605337,39985862639,146419135753,45776608019,548715563931,0,0,[(10,104386269218)],[]⟩
 else ⟨6081866923842,-1567365337633,0,0,146328743732,46363841997,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨6018643739610,-2352174144286,-1893980768043,23415594387,160205469629,51084416419,443138564406,0,0,[],[]⟩
 else (if j < 472 then ⟨6080148680412,-1172708285584,0,4273942119,127942759995,51837499832,0,0,0,[],[]⟩
 else ⟨6574035934525,-1581540558005,-1759846265832,1608106152,176558000784,33918838408,347833012842,0,0,[(10,137848853890)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨6075700522802,-788183164982,0,6448604206,106935260832,57867509384,0,0,0,[],[]⟩
 else ⟨6107424185747,-1165857194734,-1838912721456,11006435703,103190476190,61612294025,186404998392,0,0,[],[]⟩)
 else (if j < 480 then ⟨6123944357470,-360427969535,0,2746349841,93884542172,61612294025,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-1072134530260,-1513397089732,15079476781,128927485255,61612294025,442536725554,0,0,[],[]⟩
 else ⟨0,0,0,0,74142105263,61612294025,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-2919440720880,-2394869718332,0,0,0,186404998392,0,0,[],[]⟩
 else ⟨5516829765915,-2426542368681,0,0,0,55726540075,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-2475462513625,-2271645130282,0,0,0,186404998392,0,0,[],[]⟩
 else (if j < 520 then ⟨5497170165451,-2165520601125,0,6698800805,0,61612294025,0,0,0,[],[]⟩
 else ⟨0,-2067067128351,-2148420542233,0,0,0,186404998392,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨5810628516747,-1609751598132,0,0,0,53521670709,0,0,0,[],[]⟩
 else ⟨0,-1694254565057,-2025195954183,0,0,0,186404998392,0,0,[],[]⟩)
 else (if j < 528 then ⟨5990110851935,-1201356212858,0,0,0,50790088038,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-1380992338293,-1901971366133,0,0,0,186404998392,0,0,[],[]⟩
 else ⟨5877377498829,-1041018043004,0,8495780940,0,60970133593,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-1067730111528,-1778746778083,0,0,0,186404998392,0,0,[],[]⟩
 else ⟨6222387860243,-784249050749,0,0,0,51661305798,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-769187891351,-1655522190033,0,0,0,186404998392,0,0,[],[]⟩
 else (if j < 540 then ⟨6123944357470,-419884151411,0,1373174921,0,61612294025,0,0,0,[],[]⟩
 else ⟨0,-492898352199,-1532297601983,0,0,0,186404998392,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,61612294025,0,0,0,[],[]⟩
 else ⟨5373310122512,-2561982848581,0,5643353329,0,61612294025,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-2361133631071,-2290545642533,0,0,0,186404998392,0,0,[],[]⟩
 else (if j < 580 then ⟨6590259487305,-2266590725159,0,3018701307,182126731888,0,0,0,0,[],[]⟩
 else ⟨0,-1952738245796,-2167321054484,0,0,0,186404998392,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨6755658751766,-1797828109580,0,2650099091,159632511067,5578581586,0,0,0,[],[]⟩
 else ⟨0,-1571029977007,-2044096466434,0,0,0,186404998392,0,0,[],[]⟩)
 else (if j < 588 then ⟨6613119842885,-1201356212858,0,0,80343110640,19478080936,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-1257767750243,-1920871878384,0,0,0,186404998392,0,0,[],[]⟩
 else ⟨5999630174414,-943269163688,0,3065287644,37206784837,55782040919,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-948625048240,-1797647290334,0,0,0,186404998392,0,0,[],[]⟩
 else ⟨5999346594499,-587190333614,0,686587460,60378979391,61612294025,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-650609626871,-1674422702284,0,0,0,186404998392,0,0,[],[]⟩
 else (if j < 600 then ⟨6123944357470,-280935862721,0,0,78855637336,61612294025,0,0,0,[],[]⟩
 else ⟨0,-369673764150,-1551198114234,0,0,0,186404998392,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-51692694201,0,0,95018819357,61612294025,0,0,0,[],[]⟩
 else ⟨6975853828230,-1698764276591,0,3009619732,0,6751149082,0,0,0,[],[⟨1,2,122,64265723487⟩]⟩)
 else (if j < 641 then ⟨0,-1838409363242,-2186221566735,0,0,0,186404998392,0,0,[],[]⟩
 else (if j < 644 then ⟨7187404830000,-1286176795147,0,0,0,9238325453,0,0,0,[],[⟨1,2,122,85270967187⟩]⟩
 else ⟨0,-1447805388957,-2062996978685,0,0,0,186404998392,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨7089314922555,-1192288377763,0,0,0,4773821672,0,0,0,[],[⟨2,1,286,67007077340⟩]⟩
 else ⟨0,-1134543162193,-1939772390635,0,0,0,186404998392,0,0,[],[]⟩)
 else (if j < 652 then ⟨5998577402957,-864988049864,0,0,0,61612294025,0,0,0,[],[⟨2,1,286,41276190476⟩]⟩
 else (if j < 653 then ⟨0,-830046783760,-1816547802585,0,0,0,186404998392,0,0,[],[]⟩
 else ⟨6121801991007,-535382509433,0,0,0,61612294025,0,0,0,[],[⟨2,1,286,41276190476⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-532031362390,-1693323214535,0,0,0,186404998392,0,0,[],[]⟩
 else ⟨6225229989997,-207044188184,0,0,0,61612294025,0,0,0,[],[⟨2,1,286,34677327456⟩]⟩)
 else (if j < 661 then ⟨0,-246449176100,-1570098626485,0,0,0,186404998392,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-119658941717,0,0,33001247914,61612294025,0,0,0,[],[⟨2,1,286,35256676191⟩]⟩
 else ⟨7115219271420,-1797802598271,0,0,0,0,0,0,0,[],[⟨1,1,162,179780259827⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨7178071511473,-1438242078617,0,0,0,0,0,0,0,[],[⟨1,1,162,179780259827⟩]⟩
 else ⟨7277319094699,-1078681558963,0,0,84349352820,0,0,0,0,[],[⟨1,1,162,95430907007⟩]⟩)
 else (if j < 717 then ⟨6361131697977,-794008487367,0,0,63967051872,50472850277,0,0,0,[],[⟨1,2,156,7624314911⟩,⟨1,1,162,65204787573⟩]⟩
 else (if j < 721 then ⟨6873670904337,-368297165667,0,0,24552051199,34210645404,0,0,0,[],[⟨1,1,162,112488677818⟩]⟩
 else ⟨0,-432225328240,0,0,45692122485,57164441277,0,0,0,[],[⟨1,1,162,101341128875⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨6901587524990,-1864372874576,0,0,0,0,0,0,0,[],[⟨1,2,186,186437287458⟩]⟩
 else (if j < 769 then ⟨6775473712029,-1528277075530,0,0,0,0,0,0,0,[],[⟨1,2,186,188783759518⟩]⟩
 else ⟨6981717981556,-1641149399708,0,0,0,4325796149,0,0,0,[],[⟨1,2,186,222948271924⟩]⟩))
 else (if j < 777 then ⟨7336028887132,-659159349098,0,0,71725131386,467691169,0,0,0,[],[⟨1,2,186,78119136556⟩]⟩
 else (if j < 781 then ⟨7228167157655,-985726265043,0,0,0,4325796149,0,0,0,[],[⟨1,2,186,222948271924⟩]⟩
 else ⟨0,-964992071723,0,0,180640166004,61612294025,0,0,0,[],[]⟩))))))))

def p35_clean42 : Book := ⟨35,true,false,39937773635191,-58145007566918,9703119550488,-371903751441,4384615385,463831494923550,61612294025,10268715671,⟨75,17,14,0,0,0,0,0⟩,p35_clean42Rates⟩
def p35_clean42Root : AcrossRates := ⟨8000000000,78250964117,3695544349375,-1341536636440,-1746187670912,4027708881483,1,44⟩

theorem p35_clean42_upper : weightedUpper p35_clean42 = -12636529995349 := by decide +kernel

theorem p35_clean42_private : PrivOK p35_clean42 := by
  have a : groups.all (fun p => (p35_clean42.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p35_clean42Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p35_clean42Test0 : p35_clean42Keys0.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p35_clean42Test2 : p35_clean42Keys2.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p35_clean42Test4 : p35_clean42Keys4.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p35_clean42Test6 : p35_clean42Keys6.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p35_clean42Test8 : p35_clean42Keys8.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p35_clean42Test10 : p35_clean42Keys10.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p35_clean42Test12 : p35_clean42Keys12.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p35_clean42Test14 : p35_clean42Keys14.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p35_clean42Test16 : p35_clean42Keys16.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p35_clean42Test18 : p35_clean42Keys18.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p35_clean42Test20 : p35_clean42Keys20.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p35_clean42Test22 : p35_clean42Keys22.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p35_clean42Test24 : p35_clean42Keys24.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p35_clean42Test26 : p35_clean42Keys26.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p35_clean42Test28 : p35_clean42Keys28.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p35_clean42Test30 : p35_clean42Keys30.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p35_clean42Test32 : p35_clean42Keys32.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p35_clean42Test34 : p35_clean42Keys34.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p35_clean42Test36 : p35_clean42Keys36.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p35_clean42Test38 : p35_clean42Keys38.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p35_clean42Test40 : p35_clean42Keys40.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p35_clean42Test42 : p35_clean42Keys42.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p35_clean42Test44 : p35_clean42Keys44.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p35_clean42Test46 : p35_clean42Keys46.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p35_clean42Test48 : p35_clean42Keys48.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p35_clean42Test50 : p35_clean42Keys50.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p35_clean42Test52 : p35_clean42Keys52.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p35_clean42Test54 : p35_clean42Keys54.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p35_clean42Test56 : p35_clean42Keys56.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p35_clean42Test58 : p35_clean42Keys58.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p35_clean42Test60 : p35_clean42Keys60.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p35_clean42Test62 : p35_clean42Keys62.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p35_clean42Test64 : p35_clean42Keys64.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p35_clean42Test66 : p35_clean42Keys66.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p35_clean42Test68 : p35_clean42Keys68.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p35_clean42Test70 : p35_clean42Keys70.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p35_clean42Test72 : p35_clean42Keys72.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p35_clean42Test74 : p35_clean42Keys74.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p35_clean42Test76 : p35_clean42Keys76.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p35_clean42Test78 : p35_clean42Keys78.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p35_clean42Test80 : p35_clean42Keys80.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p35_clean42Test82 : p35_clean42Keys82.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p35_clean42Test84 : p35_clean42Keys84.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p35_clean42Test86 : p35_clean42Keys86.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p35_clean42Test88 : p35_clean42Keys88.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p35_clean42Test90 : p35_clean42Keys90.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p35_clean42Test92 : p35_clean42Keys92.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p35_clean42Test94 : p35_clean42Keys94.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p35_clean42Test96 : p35_clean42Keys96.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p35_clean42Test98 : p35_clean42Keys98.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p35_clean42Test100 : p35_clean42Keys100.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p35_clean42Test102 : p35_clean42Keys102.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p35_clean42Test104 : p35_clean42Keys104.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p35_clean42Test106 : p35_clean42Keys106.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p35_clean42Test108 : p35_clean42Keys108.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p35_clean42Test110 : p35_clean42Keys110.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p35_clean42Test112 : p35_clean42Keys112.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p35_clean42Test114 : p35_clean42Keys114.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p35_clean42Test116 : p35_clean42Keys116.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p35_clean42Test118 : p35_clean42Keys118.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p35_clean42Test120 : p35_clean42Keys120.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p35_clean42Test122 : p35_clean42Keys122.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p35_clean42Test124 : p35_clean42Keys124.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p35_clean42Test126 : p35_clean42Keys126.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p35_clean42Test128 : p35_clean42Keys128.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p35_clean42Test130 : p35_clean42Keys130.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p35_clean42Test132 : p35_clean42Keys132.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p35_clean42Test134 : p35_clean42Keys134.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p35_clean42Test136 : p35_clean42Keys136.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p35_clean42Test138 : p35_clean42Keys138.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p35_clean42Test140 : p35_clean42Keys140.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p35_clean42Test142 : p35_clean42Keys142.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p35_clean42Test144 : p35_clean42Keys144.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p35_clean42Test146 : p35_clean42Keys146.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p35_clean42Test148 : p35_clean42Keys148.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p35_clean42Test150 : p35_clean42Keys150.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p35_clean42Test152 : p35_clean42Keys152.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p35_clean42Test154 : p35_clean42Keys154.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p35_clean42Test156 : p35_clean42Keys156.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p35_clean42Test158 : p35_clean42Keys158.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel
private def p35_clean42Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p35_clean42Test160 : p35_clean42Keys160.all (sevenTest true p35_clean42 p35_clean42Root) = true := by decide +kernel

theorem p35_clean42_checked : SevenChecked true p35_clean42 p35_clean42Root := by
  apply seven_of_test
  rw [show groups = p35_clean42Keys0 ++ p35_clean42Keys2 ++ p35_clean42Keys4 ++ p35_clean42Keys6 ++ p35_clean42Keys8 ++ p35_clean42Keys10 ++ p35_clean42Keys12 ++ p35_clean42Keys14 ++ p35_clean42Keys16 ++ p35_clean42Keys18 ++ p35_clean42Keys20 ++ p35_clean42Keys22 ++ p35_clean42Keys24 ++ p35_clean42Keys26 ++ p35_clean42Keys28 ++ p35_clean42Keys30 ++ p35_clean42Keys32 ++ p35_clean42Keys34 ++ p35_clean42Keys36 ++ p35_clean42Keys38 ++ p35_clean42Keys40 ++ p35_clean42Keys42 ++ p35_clean42Keys44 ++ p35_clean42Keys46 ++ p35_clean42Keys48 ++ p35_clean42Keys50 ++ p35_clean42Keys52 ++ p35_clean42Keys54 ++ p35_clean42Keys56 ++ p35_clean42Keys58 ++ p35_clean42Keys60 ++ p35_clean42Keys62 ++ p35_clean42Keys64 ++ p35_clean42Keys66 ++ p35_clean42Keys68 ++ p35_clean42Keys70 ++ p35_clean42Keys72 ++ p35_clean42Keys74 ++ p35_clean42Keys76 ++ p35_clean42Keys78 ++ p35_clean42Keys80 ++ p35_clean42Keys82 ++ p35_clean42Keys84 ++ p35_clean42Keys86 ++ p35_clean42Keys88 ++ p35_clean42Keys90 ++ p35_clean42Keys92 ++ p35_clean42Keys94 ++ p35_clean42Keys96 ++ p35_clean42Keys98 ++ p35_clean42Keys100 ++ p35_clean42Keys102 ++ p35_clean42Keys104 ++ p35_clean42Keys106 ++ p35_clean42Keys108 ++ p35_clean42Keys110 ++ p35_clean42Keys112 ++ p35_clean42Keys114 ++ p35_clean42Keys116 ++ p35_clean42Keys118 ++ p35_clean42Keys120 ++ p35_clean42Keys122 ++ p35_clean42Keys124 ++ p35_clean42Keys126 ++ p35_clean42Keys128 ++ p35_clean42Keys130 ++ p35_clean42Keys132 ++ p35_clean42Keys134 ++ p35_clean42Keys136 ++ p35_clean42Keys138 ++ p35_clean42Keys140 ++ p35_clean42Keys142 ++ p35_clean42Keys144 ++ p35_clean42Keys146 ++ p35_clean42Keys148 ++ p35_clean42Keys150 ++ p35_clean42Keys152 ++ p35_clean42Keys154 ++ p35_clean42Keys156 ++ p35_clean42Keys158 ++ p35_clean42Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p35_clean42Test0, p35_clean42Test2, p35_clean42Test4, p35_clean42Test6, p35_clean42Test8, p35_clean42Test10, p35_clean42Test12, p35_clean42Test14, p35_clean42Test16, p35_clean42Test18, p35_clean42Test20, p35_clean42Test22, p35_clean42Test24, p35_clean42Test26, p35_clean42Test28, p35_clean42Test30, p35_clean42Test32, p35_clean42Test34, p35_clean42Test36, p35_clean42Test38, p35_clean42Test40, p35_clean42Test42, p35_clean42Test44, p35_clean42Test46, p35_clean42Test48, p35_clean42Test50, p35_clean42Test52, p35_clean42Test54, p35_clean42Test56, p35_clean42Test58, p35_clean42Test60, p35_clean42Test62, p35_clean42Test64, p35_clean42Test66, p35_clean42Test68, p35_clean42Test70, p35_clean42Test72, p35_clean42Test74, p35_clean42Test76, p35_clean42Test78, p35_clean42Test80, p35_clean42Test82, p35_clean42Test84, p35_clean42Test86, p35_clean42Test88, p35_clean42Test90, p35_clean42Test92, p35_clean42Test94, p35_clean42Test96, p35_clean42Test98, p35_clean42Test100, p35_clean42Test102, p35_clean42Test104, p35_clean42Test106, p35_clean42Test108, p35_clean42Test110, p35_clean42Test112, p35_clean42Test114, p35_clean42Test116, p35_clean42Test118, p35_clean42Test120, p35_clean42Test122, p35_clean42Test124, p35_clean42Test126, p35_clean42Test128, p35_clean42Test130, p35_clean42Test132, p35_clean42Test134, p35_clean42Test136, p35_clean42Test138, p35_clean42Test140, p35_clean42Test142, p35_clean42Test144, p35_clean42Test146, p35_clean42Test148, p35_clean42Test150, p35_clean42Test152, p35_clean42Test154, p35_clean42Test156, p35_clean42Test158, p35_clean42Test160]

end Erdos151.Order67.Master
