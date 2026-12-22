import order67_lean.master.AcrossCheck

/-! Integer prices for H = 37 at 50 ≤ E ≤ 84. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p37_e50Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,39258915,538661969,0,1256541650,0,0,[],[]⟩
 else ⟨0,0,0,0,1997031383,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,982190239,274351411,0,1256541650,3380058133,1077035700,[],[]⟩
 else (if j < 57 then ⟨-677831082,0,-3345510414,169457770,615436236,0,1256541650,0,0,[],[]⟩
 else ⟨-237556635861,0,0,0,274351411,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-7179690829,0,-2513083300,982190239,274351411,0,1256541650,3299168232,0,[],[]⟩
 else ⟨0,-29124714095,-193470648,42149022,611286728,0,1256541650,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-238654041506,0,0,274351411,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-45067984601,-1964380478,982190239,274351411,0,1256541650,2071306528,1077035700,[],[]⟩
 else ⟨-5195810933,0,-9121959874,502234879,692210503,0,1256541650,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-110078317930,0,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨-7051273575,0,-5026166600,739654264,274351411,0,1256541650,0,0,[],[]⟩)
 else (if j < 117 then ⟨-387332047,-32221890682,-2632802673,96833012,688060995,0,1256541650,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-221254041506,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨-7179690829,-64424804283,-4477463778,982190239,274351411,0,1256541650,1819430537,1077035700,[],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-28717363195,-157035661,25880326,683911486,0,1256541650,0,155281959,[],[]⟩
 else ⟨0,-111175723575,0,0,274351411,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-44105104913,-3928760955,959180413,274351411,0,1256541650,440417360,1054025874,[],[]⟩
 else (if j < 169 then ⟨-7486666171,0,-12238539107,567594521,631699924,0,1256541650,0,0,[],[]⟩
 else ⟨-67585545287,0,0,0,274351411,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-8751598835,0,-7539249900,725711104,274351411,0,1393314254,0,0,[(8,120784715)],[]⟩
 else ⟨-4927452048,-45521585807,-8557092080,441930116,764835261,0,1256541650,0,0,[],[]⟩)
 else (if j < 174 then ⟨-1456816165,-200940409175,0,40347088,274351411,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-8095815915,-61371367902,-6990547078,870222057,274351411,0,1256541650,0,0,[],[]⟩
 else ⟨-677831082,-32657639235,-2791592037,96833012,760685753,0,1256541650,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-102475723575,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨-6582698125,-47575762243,-6441844255,907566151,274351411,0,1256541650,0,1002411612,[(10,53405830)],[]⟩)
 else (if j < 181 then ⟨0,-28482441521,-235553492,19191032,756536245,0,1256541650,0,115146192,[],[]⟩
 else (if j < 182 then ⟨0,-68682950932,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨0,-43970578957,-5893141433,982190239,274351411,0,1256541650,0,1077035700,[(7,78028098)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-9298892108,0,-14302133879,561159768,619052276,0,1256541650,0,0,[],[]⟩
 else ⟨-46339158965,0,0,0,274351411,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-9879525017,0,-10052333200,640218059,274351411,0,1256541650,9532629570,0,[(11,1086153265)],[]⟩
 else (if j < 229 then ⟨-6010825251,-46629390529,-8901454346,322033292,841609528,0,1256541650,0,0,[],[]⟩
 else ⟨-2945910002,-177616311501,0,0,274351411,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-8622170676,-51750826249,-9503630378,709532584,274351411,0,1256541650,0,0,[(7,357361230)],[]⟩
 else ⟨-4659093163,-44630629570,-7992224286,381625353,837460020,0,1256541650,0,0,[],[]⟩)
 else (if j < 234 then ⟨-1569788012,-92205935563,0,0,274351411,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-7846939566,-51316695439,-8954927555,839112513,274351411,0,1256541650,0,933957974,[(6,290714203)],[]⟩
 else ⟨-823080599,-32560806223,-2659882366,72624759,833310512,0,1256541650,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-338915541,-62769979085,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨-6760239905,-48064002138,-8406224733,929758873,274351411,0,1256541650,0,1024604334,[(9,170234643)],[]⟩)
 else (if j < 241 then ⟨0,-27730852940,-1152253007,0,582110370,0,1256541650,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-47436564610,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨0,-43868017681,-7857521911,977062175,274351411,0,1256541650,0,1071907636,[(6,321123530)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-11111118045,0,-16365728650,554725014,606404628,0,1256541650,0,0,[],[]⟩
 else ⟨-33591327172,0,0,0,274351411,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-9299379746,-53682916418,-14212971945,537047823,681329024,0,1256541650,0,1038870897,[],[]⟩
 else (if j < 288 then ⟨-4757780543,-150022919333,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨-6720777176,-48386359637,-10398064116,405232071,829375523,0,1256541650,0,1055101644,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-3139576025,-80366359538,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨-2095488369,-37427747084,-3984487629,34414851,910084779,0,1256541650,0,206489108,[],[]⟩)
 else (if j < 294 then ⟨-1908703553,-55810481896,0,0,274351411,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-8364837749,-52740915444,-10919308033,903849786,274351411,0,1256541650,0,998695247,[],[]⟩
 else ⟨-677831082,-31443672284,-1947174625,0,905935271,0,1256541650,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-677831082,-42917106840,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨-7857521911,-49217492179,-10370605211,982190239,274351411,0,1256541650,0,1077035700,[],[]⟩)
 else (if j < 301 then ⟨0,-27541162017,-689652018,0,810082717,0,1256541650,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-34688732817,0,0,274351411,0,0,0,0,[],[]⟩
 else ⟨0,-43970578957,-9821902388,982190239,274351411,0,1256541650,0,1077035700,[],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨13653022343,0,-16973128277,723414062,533127588,0,1256541650,0,0,[],[]⟩
 else ⟨-8553201777,0,0,179505950,0,274351411,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨12420745123,-28553208707,-10931441146,531266572,725275078,274351411,1256541650,0,0,[],[]⟩
 else (if j < 344 then ⟨15234830099,-128590766803,0,179505950,0,274351411,0,0,0,[],[]⟩
 else ⟨15210489497,-22336479401,-7134995261,385069205,803868378,274351411,1256541650,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨16854995534,-60467002044,0,179505950,0,274351411,0,0,0,[],[]⟩
 else ⟨16864440479,-18945406753,-5289191801,380846011,808017886,274351411,1256541650,0,0,[(7,17959771)],[]⟩)
 else (if j < 352 then ⟨18475160968,-36678970168,0,179505950,0,274351411,0,0,0,[],[]⟩
 else (if j < 353 then ⟨20896216547,-9632697288,-471106984,79394682,812167394,274351411,1256541650,0,0,[(11,52961853)],[]⟩
 else ⟨20095326403,-23974871513,0,179505950,0,274351411,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨20387606416,-12110674991,-2010036988,345491628,751101556,274351411,1256541650,0,0,[(2,162508250)],[]⟩
 else ⟨21715491838,-15704346145,0,179505950,0,274351411,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-7884515349,1683540891,224644200,820466410,274351411,1256541650,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-9650607422,0,179505950,0,274351411,0,0,0,[],[]⟩
 else ⟨7767836208,0,-30067873428,1256541650,0,0,3739670493,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-1698516856,0,0,179505950,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨15089021083,-30449518330,-14397759986,543914220,712627430,0,1256541650,0,0,[],[]⟩
 else ⟨18004287243,-119915341449,0,179505950,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨12717588879,-27336607434,-10799219787,494161102,762380548,274351411,1256541650,0,0,[],[]⟩
 else (if j < 404 then ⟨19624452678,-55005940690,0,179505950,0,0,0,0,0,[],[]⟩
 else ⟨14661023683,-23294490928,-8466285268,453752431,802789219,274351411,1256541650,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨16854995534,-35947382296,0,179505950,0,274351411,0,0,0,[],[]⟩
 else ⟨18486029076,-14175703531,-3921069977,178147437,867609947,274351411,1256541650,0,0,[(5,91697123)],[]⟩)
 else (if j < 412 then ⟨18475160968,-24236263326,0,179505950,0,274351411,0,0,0,[],[]⟩
 else (if j < 413 then ⟨19451385340,-12402088435,-2646938767,259998583,776698156,274351411,2113688142,0,0,[],[]⟩
 else ⟨20095326403,-16561525770,0,179505950,0,274351411,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨21242940178,-9744387923,-829542409,238574907,804559916,274351411,1825765564,0,0,[],[]⟩
 else ⟨21715491838,-10904978921,0,179505950,0,274351411,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-9192876785,-280839586,327814436,802789219,274351411,1256541650,0,0,[],[]⟩
 else (if j < 452 then ⟨0,-6401683905,0,179505950,0,274351411,0,0,0,[],[]⟩
 else ⟨11486645415,-38593265021,-21118940319,791690499,464851151,0,4830650516,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨16384121808,-113486613448,0,179505950,0,0,0,0,0,[],[]⟩
 else ⟨15558439403,-28844624288,-13997197638,485236930,771304720,0,3794507273,0,0,[],[]⟩)
 else (if j < 460 then ⟨18004287243,-53411742124,0,179505950,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨20105166933,-18254294834,-8042612267,119416668,964423903,0,2329064797,0,0,[],[]⟩
 else ⟨19624452678,-32306674727,0,179505950,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨17853005607,-14448890939,-5593868969,54754691,923052499,274351411,1256541650,0,0,[(2,561692327)],[]⟩
 else ⟨21244618113,-20944058310,0,179505950,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨19222905802,-12169690786,-4681911446,86037846,1009885215,274351411,1961992118,0,0,[(2,382791567)],[]⟩
 else (if j < 472 then ⟨18475160968,-16770639221,0,179505950,0,274351411,0,0,0,[],[]⟩
 else ⟨20344857253,-10569281808,-3342625709,148314594,934960819,274351411,1854552154,0,0,[(4,144768238)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨20095326403,-11619295275,0,179505950,0,274351411,0,0,0,[],[]⟩
 else ⟨20834342372,-10550038659,-2793922886,289649633,860036423,274351411,1687994229,0,0,[],[]⟩)
 else (if j < 480 then ⟨5025368765,-5092556179,0,179505950,0,274351411,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6933639458,-2245220064,174044955,1042051745,274351411,1367448392,0,0,[(9,49853991)],[]⟩
 else ⟨0,-1451907967,0,0,179505950,274351411,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-20627371218,-12834394943,0,0,0,1256541650,0,0,[],[]⟩
 else ⟨-15749549645,-118481429963,0,4196214882,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-17336378202,-11193462122,0,0,0,1256541650,0,0,[],[]⟩
 else (if j < 520 then ⟨19440334843,-28730792383,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-14045385186,-9552529302,0,0,0,1256541650,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨21060500278,-18713217370,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-10754392170,-7911596481,0,0,0,1256541650,0,0,[],[]⟩)
 else (if j < 528 then ⟨22680665713,-12054606188,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-8317466995,-6270663660,0,0,0,1256541650,0,0,[],[]⟩
 else ⟨19420748957,-9573761228,0,0,0,274351411,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-5917709448,-5307006186,0,0,0,1256541650,0,0,[],[]⟩
 else ⟨13616077033,-3929982887,0,0,0,274351411,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-4056260369,-4758303364,0,0,0,1256541650,0,0,[],[]⟩
 else (if j < 540 then ⟨13516460844,-1861449079,0,0,0,274351411,0,0,0,[],[]⟩
 else ⟨0,-2194811290,-4209600542,0,0,0,1256541650,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-274726382,0,0,0,274351411,0,0,0,[],[]⟩
 else ⟨-32695395491,-169357951865,0,6314445612,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-16787675379,-11642750522,0,0,0,1256541650,0,0,[],[]⟩
 else (if j < 580 then ⟨14478416887,-29432649434,0,620239745,0,0,0,0,0,[],[]⟩
 else ⟨0,-13496682363,-10001817701,0,0,0,1256541650,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨21060500278,-11850573896,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-10205689347,-8389200367,0,0,0,1256541650,0,0,[],[]⟩)
 else (if j < 588 then ⟨20006883977,-8559580880,0,0,0,167111358,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7768764172,-7820089486,0,0,0,1256541650,0,0,[],[]⟩
 else ⟨21060723880,-6122655705,0,0,481915769,202506704,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-5369006625,-7271386664,0,0,0,1256541650,0,0,[],[]⟩
 else ⟨20255423611,-4379271286,0,0,820466410,274351411,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-3507557546,-6722683842,0,0,0,1256541650,0,0,[],[]⟩
 else (if j < 600 then ⟨20804126434,-2189635643,0,0,820466410,274351411,0,0,0,[],[]⟩
 else ⟨0,-1646108467,-6173981019,0,0,0,1256541650,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,656373128,274351411,0,0,0,[],[]⟩
 else ⟨22250370852,-20177805147,0,200742636,0,0,0,0,0,[],[⟨1,2,122,735996183⟩]⟩)
 else (if j < 641 then ⟨0,-12947979541,-10881875609,0,0,0,1256541650,0,0,[],[]⟩
 else (if j < 644 then ⟨24744710155,-10253988369,0,0,0,0,0,0,0,[],[⟨1,2,122,614034980⟩]⟩
 else ⟨0,-9656986525,-10333172787,0,0,0,1256541650,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨26320068822,-6924292356,0,0,0,0,0,0,0,[],[⟨1,2,122,606567185⟩]⟩
 else ⟨0,-7220061350,-9784469964,0,0,0,1256541650,0,0,[],[]⟩)
 else (if j < 652 then ⟨20513882420,-4417650576,0,0,0,274351411,0,0,0,[],[⟨1,2,122,461923685⟩]⟩
 else (if j < 653 then ⟨0,-4820303803,-9235767142,0,0,0,1256541650,0,0,[],[]⟩
 else ⟨19605560512,-4327662763,0,0,0,272257020,0,0,0,[],[⟨2,1,286,424209850⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-2958854724,-8687064319,0,0,0,1256541650,0,0,[],[]⟩
 else ⟨17685226016,-2645835057,0,0,0,274351411,0,0,0,[],[⟨2,1,286,479461446⟩]⟩)
 else (if j < 661 then ⟨0,-1097405645,-8138361497,0,0,0,1256541650,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1188119819,0,0,0,274351411,0,0,0,[],[⟨2,1,286,472055588⟩]⟩
 else ⟨22853320883,-14626993902,0,0,0,0,0,0,0,[],[⟨1,1,162,1342869235⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨24640333189,-13139556984,0,0,0,0,0,0,0,[],[⟨1,2,156,319579354⟩,⟨1,1,162,1322865269⟩]⟩
 else ⟨24549877304,-9854667738,0,0,0,0,0,0,0,[],[⟨1,1,162,1642444623⟩]⟩)
 else (if j < 717 then ⟨19092720258,-7547883711,0,0,0,274351411,0,0,0,[],[⟨1,1,162,1383028801⟩]⟩
 else (if j < 721 then ⟨11397776758,-2938714588,0,0,1082888822,199198736,0,0,0,[],[]⟩
 else ⟨0,-4604391184,0,0,1371145097,274351411,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨19649997173,-19000589924,0,0,0,0,0,0,0,[],[⟨1,2,186,1900058992⟩]⟩
 else (if j < 769 then ⟨19583138516,-17603202029,0,0,0,0,0,0,0,[],[⟨1,2,186,2140332001⟩]⟩
 else ⟨20173294518,-15301352932,0,0,0,0,0,0,0,[],[⟨1,2,186,2187113142⟩]⟩))
 else (if j < 777 then ⟨20528124609,-13424733030,0,19492182,0,0,0,0,0,[],[⟨1,2,186,2206080780⟩]⟩
 else (if j < 781 then ⟨892460756,-5390133322,0,19492182,0,0,0,0,0,[],[⟨1,2,186,1632180801⟩]⟩
 else ⟨0,-5495617233,0,25352399,0,0,0,0,0,[],[⟨1,2,186,1632180801⟩]⟩))))))))

def p37_e50 : Book := ⟨37,true,false,-126150368089,-295560644719,0,8992359980,34811132620,1949963690960,274351411,179505950,⟨94,12,14,0,0,3,0,0⟩,p37_e50Rates⟩
def p37_e50Root : AcrossRates := ⟨0,0,-9638375931,9638375931,0,0,2,84⟩

theorem p37_e50_upper : weightedUpper p37_e50 = -38780712288 := by decide +kernel

theorem p37_e50_private : PrivOK p37_e50 := by
  have a : groups.all (fun p => (p37_e50.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_e50Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_e50Test0 : p37_e50Keys0.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_e50Test2 : p37_e50Keys2.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_e50Test4 : p37_e50Keys4.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_e50Test6 : p37_e50Keys6.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_e50Test8 : p37_e50Keys8.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_e50Test10 : p37_e50Keys10.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_e50Test12 : p37_e50Keys12.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_e50Test14 : p37_e50Keys14.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_e50Test16 : p37_e50Keys16.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_e50Test18 : p37_e50Keys18.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_e50Test20 : p37_e50Keys20.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_e50Test22 : p37_e50Keys22.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_e50Test24 : p37_e50Keys24.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_e50Test26 : p37_e50Keys26.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_e50Test28 : p37_e50Keys28.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_e50Test30 : p37_e50Keys30.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_e50Test32 : p37_e50Keys32.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_e50Test34 : p37_e50Keys34.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_e50Test36 : p37_e50Keys36.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_e50Test38 : p37_e50Keys38.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_e50Test40 : p37_e50Keys40.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_e50Test42 : p37_e50Keys42.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_e50Test44 : p37_e50Keys44.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_e50Test46 : p37_e50Keys46.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_e50Test48 : p37_e50Keys48.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_e50Test50 : p37_e50Keys50.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_e50Test52 : p37_e50Keys52.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_e50Test54 : p37_e50Keys54.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_e50Test56 : p37_e50Keys56.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_e50Test58 : p37_e50Keys58.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_e50Test60 : p37_e50Keys60.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_e50Test62 : p37_e50Keys62.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_e50Test64 : p37_e50Keys64.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_e50Test66 : p37_e50Keys66.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_e50Test68 : p37_e50Keys68.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_e50Test70 : p37_e50Keys70.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_e50Test72 : p37_e50Keys72.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_e50Test74 : p37_e50Keys74.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_e50Test76 : p37_e50Keys76.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_e50Test78 : p37_e50Keys78.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_e50Test80 : p37_e50Keys80.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_e50Test82 : p37_e50Keys82.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_e50Test84 : p37_e50Keys84.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_e50Test86 : p37_e50Keys86.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_e50Test88 : p37_e50Keys88.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_e50Test90 : p37_e50Keys90.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_e50Test92 : p37_e50Keys92.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_e50Test94 : p37_e50Keys94.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_e50Test96 : p37_e50Keys96.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_e50Test98 : p37_e50Keys98.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_e50Test100 : p37_e50Keys100.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_e50Test102 : p37_e50Keys102.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_e50Test104 : p37_e50Keys104.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_e50Test106 : p37_e50Keys106.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_e50Test108 : p37_e50Keys108.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_e50Test110 : p37_e50Keys110.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_e50Test112 : p37_e50Keys112.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_e50Test114 : p37_e50Keys114.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_e50Test116 : p37_e50Keys116.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_e50Test118 : p37_e50Keys118.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_e50Test120 : p37_e50Keys120.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_e50Test122 : p37_e50Keys122.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_e50Test124 : p37_e50Keys124.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_e50Test126 : p37_e50Keys126.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_e50Test128 : p37_e50Keys128.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_e50Test130 : p37_e50Keys130.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_e50Test132 : p37_e50Keys132.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_e50Test134 : p37_e50Keys134.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_e50Test136 : p37_e50Keys136.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_e50Test138 : p37_e50Keys138.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_e50Test140 : p37_e50Keys140.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_e50Test142 : p37_e50Keys142.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_e50Test144 : p37_e50Keys144.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_e50Test146 : p37_e50Keys146.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_e50Test148 : p37_e50Keys148.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_e50Test150 : p37_e50Keys150.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_e50Test152 : p37_e50Keys152.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_e50Test154 : p37_e50Keys154.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_e50Test156 : p37_e50Keys156.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_e50Test158 : p37_e50Keys158.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel
private def p37_e50Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_e50Test160 : p37_e50Keys160.all (acrossTest p37_e50 p37_e50Root) = true := by decide +kernel

theorem p37_e50_checked : AcrossChecked p37_e50 p37_e50Root := by
  apply across_of_test
  rw [show groups = p37_e50Keys0 ++ p37_e50Keys2 ++ p37_e50Keys4 ++ p37_e50Keys6 ++ p37_e50Keys8 ++ p37_e50Keys10 ++ p37_e50Keys12 ++ p37_e50Keys14 ++ p37_e50Keys16 ++ p37_e50Keys18 ++ p37_e50Keys20 ++ p37_e50Keys22 ++ p37_e50Keys24 ++ p37_e50Keys26 ++ p37_e50Keys28 ++ p37_e50Keys30 ++ p37_e50Keys32 ++ p37_e50Keys34 ++ p37_e50Keys36 ++ p37_e50Keys38 ++ p37_e50Keys40 ++ p37_e50Keys42 ++ p37_e50Keys44 ++ p37_e50Keys46 ++ p37_e50Keys48 ++ p37_e50Keys50 ++ p37_e50Keys52 ++ p37_e50Keys54 ++ p37_e50Keys56 ++ p37_e50Keys58 ++ p37_e50Keys60 ++ p37_e50Keys62 ++ p37_e50Keys64 ++ p37_e50Keys66 ++ p37_e50Keys68 ++ p37_e50Keys70 ++ p37_e50Keys72 ++ p37_e50Keys74 ++ p37_e50Keys76 ++ p37_e50Keys78 ++ p37_e50Keys80 ++ p37_e50Keys82 ++ p37_e50Keys84 ++ p37_e50Keys86 ++ p37_e50Keys88 ++ p37_e50Keys90 ++ p37_e50Keys92 ++ p37_e50Keys94 ++ p37_e50Keys96 ++ p37_e50Keys98 ++ p37_e50Keys100 ++ p37_e50Keys102 ++ p37_e50Keys104 ++ p37_e50Keys106 ++ p37_e50Keys108 ++ p37_e50Keys110 ++ p37_e50Keys112 ++ p37_e50Keys114 ++ p37_e50Keys116 ++ p37_e50Keys118 ++ p37_e50Keys120 ++ p37_e50Keys122 ++ p37_e50Keys124 ++ p37_e50Keys126 ++ p37_e50Keys128 ++ p37_e50Keys130 ++ p37_e50Keys132 ++ p37_e50Keys134 ++ p37_e50Keys136 ++ p37_e50Keys138 ++ p37_e50Keys140 ++ p37_e50Keys142 ++ p37_e50Keys144 ++ p37_e50Keys146 ++ p37_e50Keys148 ++ p37_e50Keys150 ++ p37_e50Keys152 ++ p37_e50Keys154 ++ p37_e50Keys156 ++ p37_e50Keys158 ++ p37_e50Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_e50Test0, p37_e50Test2, p37_e50Test4, p37_e50Test6, p37_e50Test8, p37_e50Test10, p37_e50Test12, p37_e50Test14, p37_e50Test16, p37_e50Test18, p37_e50Test20, p37_e50Test22, p37_e50Test24, p37_e50Test26, p37_e50Test28, p37_e50Test30, p37_e50Test32, p37_e50Test34, p37_e50Test36, p37_e50Test38, p37_e50Test40, p37_e50Test42, p37_e50Test44, p37_e50Test46, p37_e50Test48, p37_e50Test50, p37_e50Test52, p37_e50Test54, p37_e50Test56, p37_e50Test58, p37_e50Test60, p37_e50Test62, p37_e50Test64, p37_e50Test66, p37_e50Test68, p37_e50Test70, p37_e50Test72, p37_e50Test74, p37_e50Test76, p37_e50Test78, p37_e50Test80, p37_e50Test82, p37_e50Test84, p37_e50Test86, p37_e50Test88, p37_e50Test90, p37_e50Test92, p37_e50Test94, p37_e50Test96, p37_e50Test98, p37_e50Test100, p37_e50Test102, p37_e50Test104, p37_e50Test106, p37_e50Test108, p37_e50Test110, p37_e50Test112, p37_e50Test114, p37_e50Test116, p37_e50Test118, p37_e50Test120, p37_e50Test122, p37_e50Test124, p37_e50Test126, p37_e50Test128, p37_e50Test130, p37_e50Test132, p37_e50Test134, p37_e50Test136, p37_e50Test138, p37_e50Test140, p37_e50Test142, p37_e50Test144, p37_e50Test146, p37_e50Test148, p37_e50Test150, p37_e50Test152, p37_e50Test154, p37_e50Test156, p37_e50Test158, p37_e50Test160]

end Erdos151.Order67.Master
