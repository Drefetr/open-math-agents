import order67_lean.master.SevenCheck

/-! Integer prices for H = 34 at 40 ≤ E ≤ 40. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p34_e40Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,89761839880,0,132802771003,0,0,[(10,29153341972)],[]⟩
 else ⟨0,0,0,0,438878485191,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,43040931123,89761839880,0,132802771003,354345977,113830946574,[(10,29153341972)],[]⟩
 else (if j < 57 then ⟨-74417091646,0,-198127952671,9302136456,89761839880,0,149074741791,0,0,[(6,12881371184)],[]⟩
 else ⟨-1844305398332,0,0,0,383908893236,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-344327448986,0,-265605542006,43040931123,89761839880,0,136081402998,0,113830946574,[(9,25874709978)],[]⟩
 else ⟨0,-7278924858846,-18604272911,9302136456,89761839880,0,152048618344,0,0,[(11,9907494631)],[]⟩)
 else (if j < 62 then ⟨0,-7219223524820,0,13888692877,128512036621,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-7733729343759,-86081862247,43040931123,89761839880,0,132802771003,0,113830946574,[(9,29396289293)],[]⟩
 else ⟨-274390766605,0,-385619686681,3984027125,89761839880,0,160784851192,0,0,[(4,1171261783)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-697468664026,0,0,42887153628,164945202318,0,0,0,0,[],[]⟩
 else ⟨-586845998593,0,-531211084013,43040931123,89761839880,0,166361921561,0,0,[(8,21820713232)],[]⟩)
 else (if j < 117 then ⟨-60975625777,-7582674885994,-213371859116,7621953222,89761839880,0,161956112975,0,0,[],[]⟩
 else (if j < 118 then ⟨-2987005182,-7406623697127,0,373375648,121632650451,0,0,0,0,[],[]⟩
 else ⟨-299908229306,-8042420884930,-351687404253,37488528663,89761839880,0,132802771003,0,108278544114,[(8,34111093652)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-7125864973981,-23155212897,2275469993,89761839880,0,255303410577,0,13652819957,[(5,17031809227)],[]⟩
 else ⟨0,-7163784227683,0,15413290792,117389480211,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-7642150268040,-172163724493,43040931123,89761839880,0,133991211598,0,113830946574,[(8,29744266692)],[]⟩
 else (if j < 169 then ⟨-485037099213,0,-657038540000,0,89761839880,0,161956112975,0,0,[],[]⟩
 else ⟨-650622580800,0,0,9950958066,152704687134,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-829364548199,0,-796816626019,43040931123,89761839880,0,185918358612,0,0,[(8,14532377739)],[]⟩
 else ⟨-265086148302,-7848975071320,-427822551492,2820949837,102724213118,0,161956112975,0,16925699021,[],[]⟩)
 else (if j < 174 then ⟨-242518549606,-7935194668394,0,0,121259274803,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-586845998593,-8630115673720,-617292946259,43040931123,89761839880,0,158123717441,0,113830946574,[(7,21136176536)],[]⟩
 else ⟨0,-7422471560017,-234602752799,0,89761839880,0,161956112975,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-2987005182,-7151657212559,0,373375648,89761839880,0,0,0,0,[],[]⟩
 else ⟨-334702578610,-8146803932841,-437769266500,41837822326,89761839880,0,132802771003,9988638646,112627837777,[(7,29153341972)],[]⟩)
 else (if j < 181 then ⟨0,-7052620844010,-46186256451,1900116438,89761839880,0,244637826241,0,11400698626,[],[]⟩
 else (if j < 182 then ⟨0,-7251527707081,0,21680682178,111122088826,0,0,0,0,[],[]⟩
 else ⟨0,-7550571192320,-258245586740,43040931123,89761839880,0,132802771003,0,113830946574,[(7,30191666205)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-729546985607,0,-983937771133,248917099,89761839880,0,161956112975,0,1493502591,[],[]⟩
 else ⟨-751974832336,0,0,3052397940,98172282403,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-853583206972,0,-1062422168026,15753444769,89761839880,0,132802771003,0,0,[(7,55057453460)],[]⟩
 else (if j < 229 then ⟨-541104962866,-8309102556886,-763532607375,6633972044,111213822255,0,161956112975,0,39803832262,[],[]⟩
 else ⟨-538108875562,-8297118207673,0,6633972044,109715778603,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-685252960927,-8542132932640,-882898488266,25026982714,89761839880,0,132802771003,0,0,[(6,50968988786)],[]⟩
 else ⟨-295590325956,-8055166081373,-525120889571,6633972044,118012278305,0,161956112975,0,0,[],[]⟩)
 else (if j < 234 then ⟨-242518549606,-7683215189007,0,0,89761839880,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-586845998593,-8630115673720,-703374808506,43040931123,89761839880,0,157872651712,0,113830946574,[(7,17334395093)],[]⟩
 else ⟨-19501482154,-7382983895939,-285657682149,2437685269,112484746438,0,161956112975,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-11371082244420,0,0,89761839880,0,0,0,0,[],[]⟩
 else ⟨-344327448986,-8175678543971,-523851128746,43040931123,89761839880,0,132802771003,156315944614,113830946574,[(6,51558487351)],[]⟩)
 else (if j < 241 then ⟨0,-6979376714038,-466688852989,1524762883,89761839880,0,132802771003,0,9148577296,[(9,34701389650)],[]⟩
 else (if j < 242 then ⟨0,-9299613300087,0,0,89761839880,0,0,0,0,[],[]⟩
 else ⟨0,-7550571192320,-344327448986,43040931123,89761839880,0,140349934320,0,113830946574,[(6,30788198888)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1226965747553,0,-1589355376795,28062259587,102825522418,0,161956112975,0,111915957576,[],[]⟩
 else ⟨-3864413644888,0,0,0,89761839880,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-910480265902,-8909406045557,-1224584413494,18943939980,113858831023,0,164948013206,0,113663639883,[],[]⟩
 else (if j < 288 then ⟨-3554227792518,-8358363521455,0,0,89761839880,0,0,0,0,[],[]⟩
 else ⟨-571014916275,-8428742370524,-823352514194,6633972044,126168798959,0,158483372331,0,39803832262,[(2,3472740644)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-3189835920945,-8137486697887,0,6633972044,89761839880,0,0,0,0,[],[]⟩
 else ⟨-265605542006,-8027542637994,-544479028100,0,132802771003,0,139239392228,0,0,[(2,22716720747)],[]⟩)
 else (if j < 294 then ⟨-243514218000,-9547553063231,0,124458549,89761839880,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-544800638093,-8514490932345,-789456670753,37785261061,89761839880,0,132802771003,133737083423,108575276512,[(10,29153341972)],[]⟩
 else ⟨0,-7395422427694,-334001677805,0,121259274803,0,161956112975,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-8107723523195,0,0,89761839880,0,0,0,0,[],[]⟩
 else ⟨-344327448986,-8175678543971,-609932990993,43040931123,89761839880,0,132802771003,165110910333,113830946574,[(10,29153341972)],[]⟩)
 else (if j < 301 then ⟨0,-6894638490791,-168957769005,0,109715778603,0,161956112975,0,0,[],[]⟩
 else (if j < 302 then ⟨0,-7149620111973,0,0,89761839880,0,0,0,0,[],[]⟩
 else ⟨0,-7550571192320,-430409311233,43040931123,89761839880,0,149337240140,0,113830946574,[(10,12618872835)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨3768984564135,0,-1692793321799,82926628423,75037614036,85317694577,161956112975,0,0,[],[]⟩
 else ⟨5645706109327,0,0,18971824429,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨3936394680610,-4077477742738,-1415535363720,80541017910,78088536303,89761839880,161956112975,0,0,[],[]⟩
 else (if j < 344 then ⟨-27674016030,-1990583832857,0,24614191029,0,74814272435,0,0,0,[],[]⟩
 else ⟨4186762176066,-3637671014993,-1129389115037,76674025628,82620840336,89761839880,161956112975,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨144181529772,-1620682674584,0,21997211441,26581696870,78172144647,0,0,0,[],[]⟩
 else ⟨4472706253461,-3144499414339,-789877993445,68359960605,84929607999,89761839880,161956112975,0,0,[],[]⟩)
 else (if j < 352 then ⟨5258290073300,-7162085227863,0,18971824429,0,65356919228,0,0,0,[],[]⟩
 else (if j < 353 then ⟨4766099075434,-2640154696818,-439193754986,59114802509,86772829126,89761839880,188577558947,0,0,[],[]⟩
 else ⟨6012861171696,-3566211367756,0,0,18971824429,41396610118,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5018316711356,-2197572758375,-161776100485,55016542670,94065450600,89761839880,187512861357,0,0,[(3,7669203253)],[]⟩
 else ⟨5031619337171,-3446346080186,0,18971824429,0,89761839880,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-1820137420067,44349221669,56347166175,105608946800,89761839880,132802771003,0,0,[(2,29153341972)],[]⟩
 else (if j < 392 then ⟨0,-2317193070546,0,18971824429,0,89761839880,0,0,0,[],[]⟩
 else ⟨4950933594469,0,-2270984514856,78389444136,80905421829,0,302520089021,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨5426274552121,0,0,18971824429,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4310783840718,-3916065026183,-1686514228824,70017382541,91938730434,57909862732,233121565566,0,0,[],[]⟩
 else ⟨2503493176572,-1761427091425,0,0,32052009665,40067791231,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨4326677157768,-3633145480778,-1341389295080,66852716298,93772773172,72213335864,210227851008,0,0,[],[]⟩
 else (if j < 404 then ⟨1452230978522,-2143412461425,0,31559680788,0,67882709601,0,0,0,[],[]⟩
 else ⟨4249472578251,-3474114817295,-1090340054429,68835225355,92455575867,89761839880,205393194602,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨4996251307024,-6571035754539,0,18971824429,0,68019869795,0,0,0,[],[]⟩
 else ⟨4499840073708,-3034308089549,-804193805745,64968233074,96987879901,89761839880,214471898465,0,0,[],[]⟩)
 else (if j < 412 then ⟨5295498619123,-4357695354117,0,18971824429,0,63031385114,0,0,0,[],[]⟩
 else (if j < 413 then ⟨4798885154149,-2521484984326,-460201784223,55016542670,102270486033,89761839880,185824969143,0,0,[(2,15170604639)],[]⟩
 else ⟨4833491384500,-3269194051907,0,18971824429,0,89761839880,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5013015064260,-2134496946516,-221256320337,55391896225,106564216750,89761839880,194218810284,0,0,[(2,8307471353)],[]⟩
 else ⟨5013015064260,-2269841652386,0,18971824429,0,89761839880,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-1740001837605,-41732640577,55016542670,106939570305,89761839880,132802771003,0,0,[(2,29153341972)],[]⟩
 else (if j < 452 then ⟨0,-1222858924136,0,0,18971824429,89761839880,0,0,0,[],[]⟩
 else ⟨5365128913799,-3209945102666,-1808042372485,26615029219,135341083756,0,203194753959,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨4621258813250,-2642071612624,0,23404893255,0,48096949266,0,0,0,[],[]⟩
 else ⟨5318437487336,-2764051068048,-1370060723091,19417262365,142538850610,20231569907,161956112975,0,0,[],[]⟩)
 else (if j < 460 then ⟨2749529512973,-2439882121899,0,29446457225,0,57989829434,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5367711651638,-2498266292356,-1096155040860,19417262365,142538850610,30866406963,135100429367,0,0,[(2,26855683608)],[]⟩
 else ⟨5865137666534,-4637909568924,0,18971824429,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5079651681430,-2586682357899,-911284269843,36283969090,125672143885,54151274064,154866286540,0,0,[(2,22328642558)],[]⟩
 else ⟨5088686840306,-3834653891687,0,18971824429,0,62242648965,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5076636381488,-2380233697843,-666385542103,39637138666,120472233401,66377617848,182267819511,0,0,[(2,13598151598)],[]⟩
 else (if j < 472 then ⟨5217836253583,-2807063073425,0,18971824429,0,64761362289,0,0,0,[],[]⟩
 else ⟨4838803778874,-2369396444420,-486861862343,51500347771,109790453452,86183465344,158161033280,0,0,[(2,3795079695)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨4797348471155,-2187934703190,0,18971824429,0,89761839880,0,0,0,[],[]⟩
 else ⟨5033822574709,-1978754159225,-307338182584,53020607412,107604882058,85104657612,172395898130,0,0,[(2,3991870515)],[]⟩)
 else (if j < 480 then ⟨4976872150915,-1522975826752,0,18971824429,0,89761839880,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-1602686924882,-127814502824,52855841160,104553959792,86270514865,176335946886,0,0,[(2,4791645756)],[]⟩
 else ⟨0,-742227944121,0,0,18971824429,89761839880,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-2612177306743,-1813947005242,0,0,0,161956112975,0,0,[],[]⟩
 else ⟨5454859999344,-2449921619126,0,15398643526,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-2269863610068,-1602729111642,0,0,0,161956112975,0,0,[],[]⟩
 else (if j < 520 then ⟨4773640196596,-2072954956053,0,14157825315,0,0,0,0,0,[],[]⟩
 else ⟨0,-1953529378835,-1391511218041,0,0,0,161956112975,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨5220424161071,-1449155191786,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-1637195147602,-1180293324441,0,0,0,161956112975,0,0,[],[]⟩)
 else (if j < 528 then ⟨4352219249389,-2184686187387,0,0,0,89761839880,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-1320860916369,-969075430840,0,0,0,161956112975,0,0,[],[]⟩
 else ⟨4691009471670,-824499977097,0,0,0,40775572735,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-1004526685136,-757857537240,0,0,0,161956112975,0,0,[],[]⟩
 else ⟨4354796070935,-1119566143769,0,0,0,89761839880,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-688192453902,-546639643639,0,0,0,161956112975,0,0,[],[]⟩
 else (if j < 540 then ⟨4328178339238,-728824570409,0,0,0,89761839880,0,0,0,[],[]⟩
 else ⟨0,-371858222669,-335421750038,0,0,0,161956112975,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-430829509284,0,0,0,89761839880,0,0,0,[],[]⟩
 else ⟨2320408411314,-9544622818430,0,311011193497,0,48096949266,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-2156235001057,-1715423443991,0,0,0,161956112975,0,0,[],[]⟩
 else (if j < 580 then ⟨5684106686833,-2073289202281,0,14171752241,0,0,0,0,0,[],[]⟩
 else ⟨0,-1808852643418,-1504205550391,0,0,0,161956112975,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨5853602457583,-1449183045638,0,0,64986195651,10206862774,0,0,0,[],[]⟩
 else ⟨0,-1492518412185,-1292987656790,0,0,0,161956112975,0,0,[],[]⟩)
 else (if j < 588 then ⟨5669106357775,-1186437041732,0,2253709247,76852439318,27957109903,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-1176184180952,-1081769763190,0,0,0,161956112975,0,0,[],[]⟩
 else ⟨5666928024716,-923691037826,0,4507418494,73543458579,36591468694,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-859849949718,-870551869589,0,0,0,161956112975,0,0,[],[]⟩
 else ⟨5680519995146,-616648247837,0,0,108372524099,45789537860,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-543515718485,-659333975988,0,0,0,161956112975,0,0,[],[]⟩
 else (if j < 600 then ⟨5699421524288,-319602929004,0,0,104499635762,52482127469,0,0,0,[],[]⟩
 else ⟨0,-227181487252,-448116082388,0,0,0,161956112975,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-206848718999,0,0,85828747908,72338367709,0,0,0,[],[]⟩
 else ⟨6294988246374,-1981092374408,0,12590968548,0,0,0,0,0,[],[⟨1,2,122,106443157549⟩]⟩)
 else (if j < 641 then ⟨0,-1707756704334,-1616899882740,0,0,0,161956112975,0,0,[],[]⟩
 else (if j < 644 then ⟨6600032956148,-1281819516687,0,0,0,0,0,0,0,[],[⟨1,2,122,114446596971⟩]⟩
 else ⟨0,-1347841676768,-1405681989140,0,0,0,161956112975,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨6364577889976,-1138113916808,0,0,0,0,0,0,0,[],[⟨2,1,286,71132119800⟩]⟩
 else ⟨0,-1031507445534,-1194464095539,0,0,0,161956112975,0,0,[],[]⟩)
 else (if j < 652 then ⟨5728556393595,-853585437606,0,0,0,37932333774,0,0,0,[],[⟨2,1,286,52165952913⟩]⟩
 else (if j < 653 then ⟨0,-715173214301,-983246201939,0,0,0,161956112975,0,0,[],[]⟩
 else ⟨5857980145862,-508763390558,0,0,0,40843710895,0,0,0,[],[⟨2,1,286,45190768326⟩,⟨1,1,136,9684389565⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-398838983068,-772028308338,0,0,0,161956112975,0,0,[],[]⟩
 else ⟨5930432525484,-182130294001,0,0,0,45789537860,0,0,0,[],[⟨2,1,286,34620742431⟩,⟨1,1,136,17536161844⟩]⟩)
 else (if j < 661 then ⟨0,-82504751835,-560810414737,0,0,0,161956112975,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-206681635972,0,0,0,72951506409,0,0,0,[],[⟨2,1,286,40481785730⟩]⟩
 else ⟨6348472222131,-1541620619592,0,0,0,0,0,0,0,[],[⟨1,2,156,77286054822⟩,⟨1,1,162,76876007137⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨6527995901891,-1235161954177,0,0,0,0,0,0,0,[],[⟨1,2,156,77286054822⟩,⟨1,1,162,76876007137⟩]⟩
 else ⟨6555234803747,-957917343433,0,0,0,0,0,0,0,[],[⟨1,1,162,155305727829⟩]⟩)
 else (if j < 717 then ⟨5736986291539,-616648247837,0,0,0,45249311828,0,0,0,[],[⟨1,1,162,108912750131⟩]⟩
 else (if j < 721 then ⟨6159724939697,-364677113948,0,0,139291893329,22197288396,0,0,0,[],[]⟩
 else ⟨0,-112705675756,0,13926926,121942814219,34220989453,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨6112047802147,-1562768379127,0,0,0,0,0,0,0,[],[⟨1,2,186,156276837913⟩]⟩
 else (if j < 769 then ⟨6096825592856,-1785142009874,0,0,0,0,0,0,0,[],[⟨1,2,186,209346613379⟩]⟩
 else ⟨6144930339503,-1741328549692,0,0,0,0,0,0,0,[],[⟨1,2,186,231798227804⟩]⟩))
 else (if j < 777 then ⟨6252851830341,-1482512642437,0,0,0,0,0,0,0,[],[⟨1,2,186,240748501419⟩]⟩
 else (if j < 781 then ⟨5063675917959,-584649228357,0,0,0,0,0,0,0,[],[⟨1,2,186,183486393166⟩]⟩
 else ⟨0,-349955007479,0,0,0,0,0,0,0,[],[⟨1,2,186,173593512998⟩]⟩))))))))

def p34_e40 : Book := ⟨34,true,false,42822497280594,-59687473985935,10725127534696,492972109371,1953717376880,511981208290645,89761839880,18971824429,⟨100,24,14,0,0,3,0,77⟩,p34_e40Rates⟩
def p34_e40Root : AcrossRates := ⟨8000000000,51059975210,1806159107566,-414478556042,-134727738431,1749575818410,5,40⟩

theorem p34_e40_upper : weightedUpper p34_e40 = -9882674271478 := by decide +kernel

theorem p34_e40_private : PrivOK p34_e40 := by
  have a : groups.all (fun p => (p34_e40.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_e40Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_e40Test0 : p34_e40Keys0.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_e40Test2 : p34_e40Keys2.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_e40Test4 : p34_e40Keys4.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_e40Test6 : p34_e40Keys6.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_e40Test8 : p34_e40Keys8.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_e40Test10 : p34_e40Keys10.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_e40Test12 : p34_e40Keys12.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_e40Test14 : p34_e40Keys14.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_e40Test16 : p34_e40Keys16.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_e40Test18 : p34_e40Keys18.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_e40Test20 : p34_e40Keys20.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_e40Test22 : p34_e40Keys22.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_e40Test24 : p34_e40Keys24.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_e40Test26 : p34_e40Keys26.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_e40Test28 : p34_e40Keys28.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_e40Test30 : p34_e40Keys30.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_e40Test32 : p34_e40Keys32.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_e40Test34 : p34_e40Keys34.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_e40Test36 : p34_e40Keys36.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_e40Test38 : p34_e40Keys38.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_e40Test40 : p34_e40Keys40.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_e40Test42 : p34_e40Keys42.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_e40Test44 : p34_e40Keys44.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_e40Test46 : p34_e40Keys46.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_e40Test48 : p34_e40Keys48.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_e40Test50 : p34_e40Keys50.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_e40Test52 : p34_e40Keys52.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_e40Test54 : p34_e40Keys54.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_e40Test56 : p34_e40Keys56.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_e40Test58 : p34_e40Keys58.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_e40Test60 : p34_e40Keys60.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_e40Test62 : p34_e40Keys62.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_e40Test64 : p34_e40Keys64.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_e40Test66 : p34_e40Keys66.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_e40Test68 : p34_e40Keys68.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_e40Test70 : p34_e40Keys70.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_e40Test72 : p34_e40Keys72.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_e40Test74 : p34_e40Keys74.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_e40Test76 : p34_e40Keys76.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_e40Test78 : p34_e40Keys78.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_e40Test80 : p34_e40Keys80.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_e40Test82 : p34_e40Keys82.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_e40Test84 : p34_e40Keys84.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_e40Test86 : p34_e40Keys86.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_e40Test88 : p34_e40Keys88.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_e40Test90 : p34_e40Keys90.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_e40Test92 : p34_e40Keys92.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_e40Test94 : p34_e40Keys94.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_e40Test96 : p34_e40Keys96.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_e40Test98 : p34_e40Keys98.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_e40Test100 : p34_e40Keys100.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_e40Test102 : p34_e40Keys102.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_e40Test104 : p34_e40Keys104.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_e40Test106 : p34_e40Keys106.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_e40Test108 : p34_e40Keys108.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_e40Test110 : p34_e40Keys110.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_e40Test112 : p34_e40Keys112.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_e40Test114 : p34_e40Keys114.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_e40Test116 : p34_e40Keys116.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_e40Test118 : p34_e40Keys118.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_e40Test120 : p34_e40Keys120.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_e40Test122 : p34_e40Keys122.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_e40Test124 : p34_e40Keys124.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_e40Test126 : p34_e40Keys126.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_e40Test128 : p34_e40Keys128.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_e40Test130 : p34_e40Keys130.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_e40Test132 : p34_e40Keys132.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_e40Test134 : p34_e40Keys134.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_e40Test136 : p34_e40Keys136.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_e40Test138 : p34_e40Keys138.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_e40Test140 : p34_e40Keys140.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_e40Test142 : p34_e40Keys142.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_e40Test144 : p34_e40Keys144.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_e40Test146 : p34_e40Keys146.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_e40Test148 : p34_e40Keys148.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_e40Test150 : p34_e40Keys150.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_e40Test152 : p34_e40Keys152.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_e40Test154 : p34_e40Keys154.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_e40Test156 : p34_e40Keys156.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_e40Test158 : p34_e40Keys158.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel
private def p34_e40Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_e40Test160 : p34_e40Keys160.all (sevenTest false p34_e40 p34_e40Root) = true := by decide +kernel

theorem p34_e40_checked : SevenChecked false p34_e40 p34_e40Root := by
  apply seven_of_test
  rw [show groups = p34_e40Keys0 ++ p34_e40Keys2 ++ p34_e40Keys4 ++ p34_e40Keys6 ++ p34_e40Keys8 ++ p34_e40Keys10 ++ p34_e40Keys12 ++ p34_e40Keys14 ++ p34_e40Keys16 ++ p34_e40Keys18 ++ p34_e40Keys20 ++ p34_e40Keys22 ++ p34_e40Keys24 ++ p34_e40Keys26 ++ p34_e40Keys28 ++ p34_e40Keys30 ++ p34_e40Keys32 ++ p34_e40Keys34 ++ p34_e40Keys36 ++ p34_e40Keys38 ++ p34_e40Keys40 ++ p34_e40Keys42 ++ p34_e40Keys44 ++ p34_e40Keys46 ++ p34_e40Keys48 ++ p34_e40Keys50 ++ p34_e40Keys52 ++ p34_e40Keys54 ++ p34_e40Keys56 ++ p34_e40Keys58 ++ p34_e40Keys60 ++ p34_e40Keys62 ++ p34_e40Keys64 ++ p34_e40Keys66 ++ p34_e40Keys68 ++ p34_e40Keys70 ++ p34_e40Keys72 ++ p34_e40Keys74 ++ p34_e40Keys76 ++ p34_e40Keys78 ++ p34_e40Keys80 ++ p34_e40Keys82 ++ p34_e40Keys84 ++ p34_e40Keys86 ++ p34_e40Keys88 ++ p34_e40Keys90 ++ p34_e40Keys92 ++ p34_e40Keys94 ++ p34_e40Keys96 ++ p34_e40Keys98 ++ p34_e40Keys100 ++ p34_e40Keys102 ++ p34_e40Keys104 ++ p34_e40Keys106 ++ p34_e40Keys108 ++ p34_e40Keys110 ++ p34_e40Keys112 ++ p34_e40Keys114 ++ p34_e40Keys116 ++ p34_e40Keys118 ++ p34_e40Keys120 ++ p34_e40Keys122 ++ p34_e40Keys124 ++ p34_e40Keys126 ++ p34_e40Keys128 ++ p34_e40Keys130 ++ p34_e40Keys132 ++ p34_e40Keys134 ++ p34_e40Keys136 ++ p34_e40Keys138 ++ p34_e40Keys140 ++ p34_e40Keys142 ++ p34_e40Keys144 ++ p34_e40Keys146 ++ p34_e40Keys148 ++ p34_e40Keys150 ++ p34_e40Keys152 ++ p34_e40Keys154 ++ p34_e40Keys156 ++ p34_e40Keys158 ++ p34_e40Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_e40Test0, p34_e40Test2, p34_e40Test4, p34_e40Test6, p34_e40Test8, p34_e40Test10, p34_e40Test12, p34_e40Test14, p34_e40Test16, p34_e40Test18, p34_e40Test20, p34_e40Test22, p34_e40Test24, p34_e40Test26, p34_e40Test28, p34_e40Test30, p34_e40Test32, p34_e40Test34, p34_e40Test36, p34_e40Test38, p34_e40Test40, p34_e40Test42, p34_e40Test44, p34_e40Test46, p34_e40Test48, p34_e40Test50, p34_e40Test52, p34_e40Test54, p34_e40Test56, p34_e40Test58, p34_e40Test60, p34_e40Test62, p34_e40Test64, p34_e40Test66, p34_e40Test68, p34_e40Test70, p34_e40Test72, p34_e40Test74, p34_e40Test76, p34_e40Test78, p34_e40Test80, p34_e40Test82, p34_e40Test84, p34_e40Test86, p34_e40Test88, p34_e40Test90, p34_e40Test92, p34_e40Test94, p34_e40Test96, p34_e40Test98, p34_e40Test100, p34_e40Test102, p34_e40Test104, p34_e40Test106, p34_e40Test108, p34_e40Test110, p34_e40Test112, p34_e40Test114, p34_e40Test116, p34_e40Test118, p34_e40Test120, p34_e40Test122, p34_e40Test124, p34_e40Test126, p34_e40Test128, p34_e40Test130, p34_e40Test132, p34_e40Test134, p34_e40Test136, p34_e40Test138, p34_e40Test140, p34_e40Test142, p34_e40Test144, p34_e40Test146, p34_e40Test148, p34_e40Test150, p34_e40Test152, p34_e40Test154, p34_e40Test156, p34_e40Test158, p34_e40Test160]

end Erdos151.Order67.Master
