import order67_lean.master.SevenWidth37

/-! Integer prices for H = 37 at 30 ≤ E ≤ 30. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p37_e30T29W1322Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,92670228732,0,92670228732,0,0,[(3,35117524361),(8,9658689269)],[]⟩
 else ⟨0,0,0,0,92670228732,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,92670228732,0,119360577705,0,0,[(10,31343349541)],[]⟩
 else (if j < 57 then ⟨0,0,-185340457463,0,92670228732,0,392053295729,0,0,[(7,13295665711)],[]⟩
 else ⟨0,0,0,0,92670228732,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-185340457463,0,92670228732,0,92670228732,179104854518,0,[(9,44776213629)],[]⟩
 else ⟨0,-11489556486588,0,0,92670228732,0,343660989687,0,0,[(11,16602007930)],[]⟩)
 else (if j < 62 then ⟨0,-11118875571662,0,0,92670228732,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-11489556486588,0,0,92670228732,0,106901957917,0,0,[(9,34825943934)],[]⟩
 else ⟨-185340457463,0,-370680914926,0,92670228732,0,432683081699,0,0,[(9,390803635)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-185340457463,0,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨-185340457463,0,-370680914926,0,92670228732,0,168140596314,0,0,[(8,16791080111)],[]⟩)
 else (if j < 117 then ⟨0,-11743979143351,-185340457463,0,92670228732,0,121934832365,0,0,[(6,15511609996)],[]⟩
 else (if j < 118 then ⟨0,-11743979143351,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨0,-11743979143351,-185340457463,0,92670228732,0,129363616773,0,0,[(8,27985133518)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-11304216029125,0,0,92670228732,0,317697565261,0,0,[(10,18262208723)],[]⟩
 else ⟨0,-11118875571662,0,0,92670228732,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-11304216029125,0,0,92670228732,0,97476846764,6323269366,0,[(8,39969595596)],[]⟩
 else (if j < 169 then ⟨-370680914926,0,-642056566933,0,92670228732,0,463809222668,0,0,[],[]⟩
 else ⟨-370680914926,0,0,0,92670228732,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-370680914926,0,-556021372389,0,92670228732,0,200490230656,0,0,[(9,4975134848)],[]⟩
 else ⟨-185340457463,-12369082715041,-370680914926,0,92670228732,0,397421165164,0,0,[(9,390803635)],[]⟩)
 else (if j < 174 then ⟨-185340457463,-12369082715041,0,0,92670228732,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-185340457463,-12369082715041,-370680914926,0,92670228732,0,149335903985,0,0,[(7,19189805841)],[]⟩
 else ⟨0,-11743979143351,-185340457463,0,92670228732,0,327055630513,0,0,[(5,18613931995)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-11743979143351,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨0,-11743979143351,-185340457463,0,92670228732,0,113507014454,0,0,[(7,31983009735)],[]⟩)
 else (if j < 181 then ⟨0,-11118875571662,0,0,92670228732,0,281942963399,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-11118875571662,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨0,-11118875571662,0,0,92670228732,0,92670228732,0,0,[(7,44776213629)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-556021372389,0,-916949451655,0,92670228732,0,498991474036,0,0,[],[]⟩
 else ⟨-556021372389,0,0,0,92670228732,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-556021372389,0,-741361829852,0,92670228732,0,263901075861,44776213629,0,[],[]⟩
 else (if j < 229 then ⟨-370680914926,-13016198100443,-642056566933,0,92670228732,0,137446442361,0,0,[],[]⟩
 else ⟨-370680914926,-12994186286730,0,0,92670228732,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-370680914926,-13016198100443,-556021372389,0,92670228732,0,190122477802,0,0,[(9,4975134848)],[]⟩
 else ⟨-185340457463,-12369082715041,-370680914926,0,92670228732,0,334057078492,0,0,[(9,390803635)],[]⟩)
 else (if j < 234 then ⟨-185340457463,-12369082715041,0,0,92670228732,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-185340457463,-12369082715041,-370680914926,0,92670228732,0,137225098885,0,0,[(7,19189805841)],[]⟩
 else ⟨0,-11743979143351,-185340457463,0,92670228732,0,250234607344,0,0,[(3,31023219991)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-11743979143351,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨0,-11743979143351,-185340457463,0,92670228732,0,104725774849,0,0,[(6,37313511358)],[]⟩)
 else (if j < 241 then ⟨0,-11118875571662,0,0,92670228732,0,214727385503,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-11118875571662,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨0,-11118875571662,0,0,92670228732,0,92670228732,0,0,[(6,52238915901)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-741361829852,0,-1191842336377,0,92670228732,0,538169620758,0,0,[],[]⟩
 else ⟨-741361829852,0,0,0,92670228732,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-556021372389,-13663313485845,-916949451655,0,92670228732,0,403735331539,0,0,[],[]⟩
 else (if j < 288 then ⟨-556021372389,-13663313485845,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨-370680914926,-12994186286730,-642056566933,0,92670228732,0,298935556535,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-370680914926,-12994186286730,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨-185340457463,-12369082715041,-370680914926,0,92670228732,0,219058273864,0,0,[(9,390803635)],[]⟩)
 else (if j < 294 then ⟨-185340457463,-12369082715041,0,0,92670228732,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-185340457463,-12369082715041,-370680914926,0,92670228732,0,114864201962,91493763100,0,[(10,22582240399)],[]⟩
 else ⟨0,-11743979143351,-185340457463,0,92670228732,0,145982305077,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-11743979143351,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨0,-11743979143351,-185340457463,0,92670228732,0,92670228732,223881068147,0,[(10,44776213629)],[]⟩)
 else (if j < 301 then ⟨0,-11118875571662,0,0,92670228732,0,92670228732,0,0,[(4,41258980914),(5,3517232715)],[]⟩
 else (if j < 302 then ⟨0,-11118875571662,0,0,92670228732,0,0,0,0,[],[]⟩
 else ⟨0,-11118875571662,0,0,92670228732,0,98586450140,75166426803,0,[(10,38859992221)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨4607283775881,0,-2131406711782,68111188558,33269783136,0,478180957450,0,0,[],[]⟩
 else ⟨10060102402071,0,0,0,334563599557,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨3865494083955,-10109451945308,-1231743502187,49310004257,70872151739,67346226488,406557215658,0,0,[(5,4127653422)],[]⟩
 else (if j < 344 then ⟨8971331906612,-4352151068525,0,45750685134,277807007567,56756591991,0,0,0,[],[]⟩
 else ⟨3507536214596,-10233736501712,-1219045908375,66574290622,70872151739,92670228732,273934813745,0,0,[(2,53950492577)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨9974820245325,-2518949095628,0,0,253748390450,29401697697,0,0,0,[],[]⟩
 else ⟨4150984006908,-8782290416475,-461071282350,9310873765,128135568596,92670228732,222206085266,0,0,[],[]⟩)
 else (if j < 352 then ⟨9853421064677,-2053027490728,0,0,223074426639,44738679603,0,0,0,[],[]⟩
 else (if j < 353 then ⟨4410811454495,-8289895193052,-182622087233,0,137446442361,92670228732,160160788349,0,0,[],[]⟩
 else ⟨9686619565427,-1564404726526,0,0,187860230967,62345777439,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨4596151911958,-7902576781000,2718370230,0,137446442361,92670228732,118221269688,0,0,[(5,19225172673)],[]⟩
 else ⟨9265470997032,-4051174286757,0,0,0,92670228732,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-7523697109659,188058827693,0,137446442361,92670228732,92670228732,0,0,[(4,132550532493)],[]⟩
 else (if j < 392 then ⟨0,-2453513558613,0,0,0,92670228732,0,0,0,[],[]⟩
 else ⟨4421943318418,0,-2539378729049,68111188558,0,0,584199253718,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨4881486778292,0,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4757693250295,-10353175921699,-1755383025749,49310004257,70872151739,0,530501070355,0,0,[],[]⟩
 else ⟨9663066767491,-4015174688563,0,22046104869,290505680976,22046104869,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4804919416837,-10398050720883,-1756718722868,66574290622,70872151739,0,280283541970,0,0,[],[]⟩
 else (if j < 404 then ⟨10377513741810,-2546132706290,0,0,254613270629,0,0,0,0,[],[]⟩
 else ⟨3645650505517,-9750730281851,-1046403044724,49310004257,70872151739,92670228732,178041981963,0,0,[(10,21148670335)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨9582989053228,-2323033499579,0,0,214565271240,48993257302,0,0,0,[],[]⟩
 else ⟨4302808905615,-8483213782763,-367962544696,0,137446442361,87836609445,191040280148,0,0,[],[]⟩)
 else (if j < 412 then ⟨8894790082106,-6324962670669,0,0,0,92670228732,0,0,0,[],[]⟩
 else (if j < 413 then ⟨4410811454495,-8186703273222,-182622087233,0,137446442361,92670228732,125130542751,0,0,[(5,12315899610)],[]⟩
 else ⟨9080130539569,-4223034804224,0,0,0,92670228732,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨4596151911958,-7799384861169,2718370230,0,137446442361,92670228732,98794381911,0,0,[(3,158392758482)],[]⟩
 else ⟨9265470997032,-2420906774881,0,0,0,92670228732,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-7412066449116,188058827693,0,137446442361,92670228732,92670228732,0,0,[(3,131326584286)],[]⟩
 else (if j < 452 then ⟨0,-1364378652455,0,0,0,92670228732,0,0,0,[],[]⟩
 else ⟨4133419553085,-12085848252664,-2983347127172,104176659225,33269783136,0,778887434213,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨6870020263862,-2670333442031,0,15196875449,33269783136,0,0,0,0,[],[]⟩
 else ⟨4757693250295,-10368372797147,-1755383025749,49310004257,70872151739,0,441239567173,0,0,[],[]⟩)
 else (if j < 460 then ⟨7608701428666,-3058492530897,0,48064993163,70872151739,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5337513741810,-8842200802752,-824678654166,0,137446442361,0,387868522712,0,0,[],[]⟩
 else ⟨7298091236649,-1666123180469,0,0,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨4771722995986,-8604417792567,-553303002159,0,137446442361,46945700205,203141838209,0,0,[(2,95650016768)],[]⟩
 else ⟨8709449624643,-4819447860039,0,0,0,92670228732,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨4225470997032,-8526862687083,-367962544696,0,137446442361,92670228732,92670228732,0,0,[(2,231875287450)],[]⟩
 else (if j < 472 then ⟨8894790082106,-3565883979636,0,0,0,92670228732,0,0,0,[],[]⟩
 else ⟨4410811454495,-8083511353391,-182622087233,0,137446442361,92670228732,92670228732,0,0,[(2,210077210458)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9080130539569,-2654123872770,0,0,0,92670228732,0,0,0,[],[]⟩
 else ⟨4596151911958,-7696192941338,2718370230,0,137446442361,92670228732,109049358830,0,0,[(2,188279133466)],[]⟩)
 else (if j < 480 then ⟨9265470997032,-1256429980684,0,0,0,92670228732,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-7308874529286,188058827693,0,137446442361,92670228732,169824079845,0,0,[(10,25775737574)],[]⟩
 else ⟨0,-547527472836,0,0,0,92670228732,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-9600805306715,-1722044466350,0,0,0,137446442361,0,0,[],[]⟩
 else ⟨7896249320863,-2503167812097,0,7598437724,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9200129570439,-1447151581628,0,0,0,137446442361,0,0,[],[]⟩
 else (if j < 520 then ⟨8198147322518,-2891326900963,0,40466555438,0,0,0,0,0,[],[]⟩
 else ⟨0,-8799453834164,-1172258696906,0,0,0,137446442361,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨8797402029643,-1666123180469,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8416045777448,-897365812184,0,0,0,137446442361,0,0,[],[]⟩)
 else (if j < 528 then ⟨10562854199273,-2360655033221,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-8081106276601,-622472927462,0,0,0,137446442361,0,0,[],[]⟩
 else ⟨8894790082106,-2193164852280,0,0,0,92670228732,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7746166775754,-347580042741,0,0,0,137446442361,0,0,[],[]⟩
 else ⟨9080130539569,-1533473207447,0,0,0,92670228732,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-7289365286711,-72687158019,0,0,0,137446442361,0,0,[],[]⟩
 else (if j < 540 then ⟨9265470997032,-593072385037,0,0,0,92670228732,0,0,0,[],[]⟩
 else ⟨0,-6901361829852,0,0,0,0,137446442361,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-98865444243,0,0,0,92670228732,0,0,0,[],[]⟩
 else ⟨9278272335432,-2336002182163,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9215326445888,-1447151581628,0,0,0,137446442361,0,0,[],[]⟩
 else (if j < 580 then ⟨9053689317807,-5350778345506,0,142310495817,0,0,0,0,0,[],[]⟩
 else ⟨0,-8814650709612,-1172258696906,0,0,0,137446442361,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨10296352822636,-1666123180469,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8413974973337,-897365812184,0,0,0,137446442361,0,0,[],[]⟩)
 else (if j < 588 then ⟨8709449624643,-1463121645194,0,0,0,92670228732,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-8013299237061,-622472927462,0,0,0,137446442361,0,0,[],[]⟩
 else ⟨8894790082106,-1212908332741,0,0,0,92670228732,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7654951251297,-347580042741,0,0,0,137446442361,0,0,[],[]⟩
 else ⟨9080130539569,-903210208454,0,0,0,92670228732,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-7211947764510,-72687158019,0,0,0,137446442361,0,0,[],[]⟩
 else (if j < 600 then ⟨9265470997032,-333224636094,0,0,73942089315,92670228732,0,0,0,[],[]⟩
 else ⟨0,-6741348273213,0,0,0,0,137446442361,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,73942089315,92670228732,0,0,0,[],[]⟩
 else ⟨10903378932758,-2789494842302,0,28306213640,0,0,0,0,0,[],[⟨1,2,122,156275892922⟩]⟩)
 else (if j < 641 then ⟨0,-8829847585061,-1172258696906,0,0,0,137446442361,0,0,[],[]⟩
 else (if j < 644 then ⟨10811465811876,-1155949801204,0,0,0,0,0,0,0,[],[⟨1,2,122,88474371586⟩]⟩
 else ⟨0,-8429171848785,-897365812184,0,0,0,137446442361,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨11109741075754,-817378282788,0,0,0,0,0,0,0,[],[⟨1,2,122,91147812747⟩]⟩
 else ⟨0,-8028496112510,-622472927462,0,0,0,137446442361,0,0,[],[]⟩)
 else (if j < 652 then ⟨9529317135769,-775727486045,0,0,0,76692158637,0,0,0,[],[⟨1,2,122,52494275294⟩]⟩
 else (if j < 653 then ⟨0,-7627820376234,-347580042741,0,0,0,137446442361,0,0,[],[]⟩
 else ⟨9943965245210,-540982812614,0,0,0,69270926458,0,0,0,[],[⟨1,2,122,65974776695⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7227144639959,-72687158019,0,0,0,137446442361,0,0,[],[]⟩
 else ⟨9582661402287,-89694847407,0,0,0,90509259082,0,0,0,[],[⟨1,2,122,45661835379⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,0,0,0,0,137446442361,0,0,[],[]⟩
 else (if j < 701 then ⟨0,118533590035,0,0,0,92670228732,0,0,0,[],[⟨1,1,136,39511196678⟩]⟩
 else ⟨11002617313499,-1562758929223,0,0,0,0,0,0,0,[],[⟨1,2,156,156275892922⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨11103837011887,-1081965625228,0,0,0,0,0,0,0,[],[⟨1,2,156,135245703154⟩]⟩
 else ⟨11289177469350,-811474218921,0,0,0,0,0,0,0,[],[⟨1,2,156,135245703154⟩]⟩)
 else (if j < 717 then ⟨10917527324378,-540982812614,0,0,5935607342,12483090066,0,0,0,[],[⟨1,1,162,116827005746⟩]⟩
 else (if j < 721 then ⟨10249237701232,-225037084176,0,0,20352250204,51595959915,0,0,0,[],[⟨1,1,162,81140663938⟩]⟩
 else ⟨0,-8574323766,0,0,0,45607762228,0,0,0,[],[⟨1,1,162,121861988195⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-2272292181639,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨10724686637154,-1958984332937,0,2489975014,0,0,0,0,0,[],[⟨1,2,186,221675666846⟩]⟩
 else ⟨10825911442713,-2111830356870,0,0,0,0,0,0,0,[],[⟨1,2,186,273693392856⟩]⟩))
 else (if j < 777 then ⟨10918201912009,-2230028806936,0,1916650274,0,0,0,0,0,[],[⟨1,2,186,312551785845⟩]⟩
 else (if j < 781 then ⟨11207311168075,-1198472577521,0,7598437724,0,0,0,0,0,[],[⟨1,2,186,237940236741⟩]⟩
 else ⟨0,-605499850802,0,7598437724,0,0,0,0,0,[],[⟨1,2,186,200337868138⟩]⟩))))))))

def p37_e30T29W1322 : Book := ⟨37,true,false,131296761389122,-85031723314711,9415454234619,130811408173,3591207207571,-2307857872182254,92670228732,0,⟨107,19,10,1,0,0,0,497⟩,p37_e30T29W1322Rates⟩
def p37_e30T29W1322Root : AcrossRates := ⟨0,0,-80000000000,1914375795349,-1254291978187,1254291978187,1,30⟩
def p37_e30T29W1322Exterior : FrontRates := ⟨20000000000,1254291978187,0,0⟩

theorem p37_e30T29W1322_upper : weightedUpper p37_e30T29W1322 = -10793799743197 := by decide +kernel

theorem p37_e30T29W1322_private : PrivOK p37_e30T29W1322 := by
  have a : groups.all (fun p => (p37_e30T29W1322.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_e30T29W1322Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_e30T29W1322Test0 : p37_e30T29W1322Keys0.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_e30T29W1322Test2 : p37_e30T29W1322Keys2.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_e30T29W1322Test4 : p37_e30T29W1322Keys4.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_e30T29W1322Test6 : p37_e30T29W1322Keys6.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_e30T29W1322Test8 : p37_e30T29W1322Keys8.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_e30T29W1322Test10 : p37_e30T29W1322Keys10.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_e30T29W1322Test12 : p37_e30T29W1322Keys12.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_e30T29W1322Test14 : p37_e30T29W1322Keys14.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_e30T29W1322Test16 : p37_e30T29W1322Keys16.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_e30T29W1322Test18 : p37_e30T29W1322Keys18.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_e30T29W1322Test20 : p37_e30T29W1322Keys20.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_e30T29W1322Test22 : p37_e30T29W1322Keys22.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_e30T29W1322Test24 : p37_e30T29W1322Keys24.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_e30T29W1322Test26 : p37_e30T29W1322Keys26.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_e30T29W1322Test28 : p37_e30T29W1322Keys28.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_e30T29W1322Test30 : p37_e30T29W1322Keys30.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_e30T29W1322Test32 : p37_e30T29W1322Keys32.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_e30T29W1322Test34 : p37_e30T29W1322Keys34.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_e30T29W1322Test36 : p37_e30T29W1322Keys36.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_e30T29W1322Test38 : p37_e30T29W1322Keys38.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_e30T29W1322Test40 : p37_e30T29W1322Keys40.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_e30T29W1322Test42 : p37_e30T29W1322Keys42.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_e30T29W1322Test44 : p37_e30T29W1322Keys44.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_e30T29W1322Test46 : p37_e30T29W1322Keys46.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_e30T29W1322Test48 : p37_e30T29W1322Keys48.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_e30T29W1322Test50 : p37_e30T29W1322Keys50.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_e30T29W1322Test52 : p37_e30T29W1322Keys52.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_e30T29W1322Test54 : p37_e30T29W1322Keys54.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_e30T29W1322Test56 : p37_e30T29W1322Keys56.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_e30T29W1322Test58 : p37_e30T29W1322Keys58.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_e30T29W1322Test60 : p37_e30T29W1322Keys60.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_e30T29W1322Test62 : p37_e30T29W1322Keys62.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_e30T29W1322Test64 : p37_e30T29W1322Keys64.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_e30T29W1322Test66 : p37_e30T29W1322Keys66.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_e30T29W1322Test68 : p37_e30T29W1322Keys68.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_e30T29W1322Test70 : p37_e30T29W1322Keys70.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_e30T29W1322Test72 : p37_e30T29W1322Keys72.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_e30T29W1322Test74 : p37_e30T29W1322Keys74.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_e30T29W1322Test76 : p37_e30T29W1322Keys76.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_e30T29W1322Test78 : p37_e30T29W1322Keys78.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_e30T29W1322Test80 : p37_e30T29W1322Keys80.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_e30T29W1322Test82 : p37_e30T29W1322Keys82.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_e30T29W1322Test84 : p37_e30T29W1322Keys84.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_e30T29W1322Test86 : p37_e30T29W1322Keys86.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_e30T29W1322Test88 : p37_e30T29W1322Keys88.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_e30T29W1322Test90 : p37_e30T29W1322Keys90.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_e30T29W1322Test92 : p37_e30T29W1322Keys92.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_e30T29W1322Test94 : p37_e30T29W1322Keys94.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_e30T29W1322Test96 : p37_e30T29W1322Keys96.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_e30T29W1322Test98 : p37_e30T29W1322Keys98.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_e30T29W1322Test100 : p37_e30T29W1322Keys100.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_e30T29W1322Test102 : p37_e30T29W1322Keys102.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_e30T29W1322Test104 : p37_e30T29W1322Keys104.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_e30T29W1322Test106 : p37_e30T29W1322Keys106.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_e30T29W1322Test108 : p37_e30T29W1322Keys108.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_e30T29W1322Test110 : p37_e30T29W1322Keys110.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_e30T29W1322Test112 : p37_e30T29W1322Keys112.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_e30T29W1322Test114 : p37_e30T29W1322Keys114.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_e30T29W1322Test116 : p37_e30T29W1322Keys116.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_e30T29W1322Test118 : p37_e30T29W1322Keys118.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_e30T29W1322Test120 : p37_e30T29W1322Keys120.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_e30T29W1322Test122 : p37_e30T29W1322Keys122.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_e30T29W1322Test124 : p37_e30T29W1322Keys124.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_e30T29W1322Test126 : p37_e30T29W1322Keys126.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_e30T29W1322Test128 : p37_e30T29W1322Keys128.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_e30T29W1322Test130 : p37_e30T29W1322Keys130.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_e30T29W1322Test132 : p37_e30T29W1322Keys132.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_e30T29W1322Test134 : p37_e30T29W1322Keys134.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_e30T29W1322Test136 : p37_e30T29W1322Keys136.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_e30T29W1322Test138 : p37_e30T29W1322Keys138.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_e30T29W1322Test140 : p37_e30T29W1322Keys140.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_e30T29W1322Test142 : p37_e30T29W1322Keys142.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_e30T29W1322Test144 : p37_e30T29W1322Keys144.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_e30T29W1322Test146 : p37_e30T29W1322Keys146.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_e30T29W1322Test148 : p37_e30T29W1322Keys148.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_e30T29W1322Test150 : p37_e30T29W1322Keys150.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_e30T29W1322Test152 : p37_e30T29W1322Keys152.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_e30T29W1322Test154 : p37_e30T29W1322Keys154.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_e30T29W1322Test156 : p37_e30T29W1322Keys156.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_e30T29W1322Test158 : p37_e30T29W1322Keys158.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel
private def p37_e30T29W1322Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_e30T29W1322Test160 : p37_e30T29W1322Keys160.all (width37Test p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752) = true := by decide +kernel

theorem p37_e30T29W1322_checked : Width37Checked p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior 1322 2043484607752 := by
  apply width37_of_test
  rw [show groups = p37_e30T29W1322Keys0 ++ p37_e30T29W1322Keys2 ++ p37_e30T29W1322Keys4 ++ p37_e30T29W1322Keys6 ++ p37_e30T29W1322Keys8 ++ p37_e30T29W1322Keys10 ++ p37_e30T29W1322Keys12 ++ p37_e30T29W1322Keys14 ++ p37_e30T29W1322Keys16 ++ p37_e30T29W1322Keys18 ++ p37_e30T29W1322Keys20 ++ p37_e30T29W1322Keys22 ++ p37_e30T29W1322Keys24 ++ p37_e30T29W1322Keys26 ++ p37_e30T29W1322Keys28 ++ p37_e30T29W1322Keys30 ++ p37_e30T29W1322Keys32 ++ p37_e30T29W1322Keys34 ++ p37_e30T29W1322Keys36 ++ p37_e30T29W1322Keys38 ++ p37_e30T29W1322Keys40 ++ p37_e30T29W1322Keys42 ++ p37_e30T29W1322Keys44 ++ p37_e30T29W1322Keys46 ++ p37_e30T29W1322Keys48 ++ p37_e30T29W1322Keys50 ++ p37_e30T29W1322Keys52 ++ p37_e30T29W1322Keys54 ++ p37_e30T29W1322Keys56 ++ p37_e30T29W1322Keys58 ++ p37_e30T29W1322Keys60 ++ p37_e30T29W1322Keys62 ++ p37_e30T29W1322Keys64 ++ p37_e30T29W1322Keys66 ++ p37_e30T29W1322Keys68 ++ p37_e30T29W1322Keys70 ++ p37_e30T29W1322Keys72 ++ p37_e30T29W1322Keys74 ++ p37_e30T29W1322Keys76 ++ p37_e30T29W1322Keys78 ++ p37_e30T29W1322Keys80 ++ p37_e30T29W1322Keys82 ++ p37_e30T29W1322Keys84 ++ p37_e30T29W1322Keys86 ++ p37_e30T29W1322Keys88 ++ p37_e30T29W1322Keys90 ++ p37_e30T29W1322Keys92 ++ p37_e30T29W1322Keys94 ++ p37_e30T29W1322Keys96 ++ p37_e30T29W1322Keys98 ++ p37_e30T29W1322Keys100 ++ p37_e30T29W1322Keys102 ++ p37_e30T29W1322Keys104 ++ p37_e30T29W1322Keys106 ++ p37_e30T29W1322Keys108 ++ p37_e30T29W1322Keys110 ++ p37_e30T29W1322Keys112 ++ p37_e30T29W1322Keys114 ++ p37_e30T29W1322Keys116 ++ p37_e30T29W1322Keys118 ++ p37_e30T29W1322Keys120 ++ p37_e30T29W1322Keys122 ++ p37_e30T29W1322Keys124 ++ p37_e30T29W1322Keys126 ++ p37_e30T29W1322Keys128 ++ p37_e30T29W1322Keys130 ++ p37_e30T29W1322Keys132 ++ p37_e30T29W1322Keys134 ++ p37_e30T29W1322Keys136 ++ p37_e30T29W1322Keys138 ++ p37_e30T29W1322Keys140 ++ p37_e30T29W1322Keys142 ++ p37_e30T29W1322Keys144 ++ p37_e30T29W1322Keys146 ++ p37_e30T29W1322Keys148 ++ p37_e30T29W1322Keys150 ++ p37_e30T29W1322Keys152 ++ p37_e30T29W1322Keys154 ++ p37_e30T29W1322Keys156 ++ p37_e30T29W1322Keys158 ++ p37_e30T29W1322Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_e30T29W1322Test0, p37_e30T29W1322Test2, p37_e30T29W1322Test4, p37_e30T29W1322Test6, p37_e30T29W1322Test8, p37_e30T29W1322Test10, p37_e30T29W1322Test12, p37_e30T29W1322Test14, p37_e30T29W1322Test16, p37_e30T29W1322Test18, p37_e30T29W1322Test20, p37_e30T29W1322Test22, p37_e30T29W1322Test24, p37_e30T29W1322Test26, p37_e30T29W1322Test28, p37_e30T29W1322Test30, p37_e30T29W1322Test32, p37_e30T29W1322Test34, p37_e30T29W1322Test36, p37_e30T29W1322Test38, p37_e30T29W1322Test40, p37_e30T29W1322Test42, p37_e30T29W1322Test44, p37_e30T29W1322Test46, p37_e30T29W1322Test48, p37_e30T29W1322Test50, p37_e30T29W1322Test52, p37_e30T29W1322Test54, p37_e30T29W1322Test56, p37_e30T29W1322Test58, p37_e30T29W1322Test60, p37_e30T29W1322Test62, p37_e30T29W1322Test64, p37_e30T29W1322Test66, p37_e30T29W1322Test68, p37_e30T29W1322Test70, p37_e30T29W1322Test72, p37_e30T29W1322Test74, p37_e30T29W1322Test76, p37_e30T29W1322Test78, p37_e30T29W1322Test80, p37_e30T29W1322Test82, p37_e30T29W1322Test84, p37_e30T29W1322Test86, p37_e30T29W1322Test88, p37_e30T29W1322Test90, p37_e30T29W1322Test92, p37_e30T29W1322Test94, p37_e30T29W1322Test96, p37_e30T29W1322Test98, p37_e30T29W1322Test100, p37_e30T29W1322Test102, p37_e30T29W1322Test104, p37_e30T29W1322Test106, p37_e30T29W1322Test108, p37_e30T29W1322Test110, p37_e30T29W1322Test112, p37_e30T29W1322Test114, p37_e30T29W1322Test116, p37_e30T29W1322Test118, p37_e30T29W1322Test120, p37_e30T29W1322Test122, p37_e30T29W1322Test124, p37_e30T29W1322Test126, p37_e30T29W1322Test128, p37_e30T29W1322Test130, p37_e30T29W1322Test132, p37_e30T29W1322Test134, p37_e30T29W1322Test136, p37_e30T29W1322Test138, p37_e30T29W1322Test140, p37_e30T29W1322Test142, p37_e30T29W1322Test144, p37_e30T29W1322Test146, p37_e30T29W1322Test148, p37_e30T29W1322Test150, p37_e30T29W1322Test152, p37_e30T29W1322Test154, p37_e30T29W1322Test156, p37_e30T29W1322Test158, p37_e30T29W1322Test160]

end Erdos151.Order67.Master
