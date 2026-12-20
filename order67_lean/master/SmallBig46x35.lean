import order67_lean.master.SevenCheck

/-! Integer prices for H = 35 at 46 ≤ E ≤ 46. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def small35_clean46Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-872421241493,0,63920484245,0,341782910038,0,0,[],[]⟩
 else ⟨0,0,0,0,396080841445,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,35075785862,63939637357,0,100759614386,0,84870362759,[(10,33550908637)],[]⟩
 else (if j < 57 then ⟨0,0,-1070452087930,0,63920484245,0,347160001461,0,0,[],[]⟩
 else ⟨-10054338797,0,0,5027169399,63920484245,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-130325417098,0,-198145765109,35094938974,63920484245,0,99015423218,53005155047,0,[(9,35295099805)],[]⟩
 else ⟨0,-7266480710580,-942572813216,0,63920484245,0,321656670838,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-7074117090087,0,0,105838628182,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-7786577261316,-70189877948,35094938974,63920484245,0,99015423218,0,84870362759,[(9,35295099805)],[]⟩
 else ⟨-127840968489,0,-1268482934367,0,63920484245,0,347936951136,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-132868137888,0,0,2513584699,63920484245,0,0,0,0,[],[]⟩
 else ⟨-278876930841,0,-396176611546,35094938974,63920484245,0,134310523023,0,0,[],[]⟩)
 else (if j < 117 then ⟨0,-7670451535345,-1140603659653,0,63920484245,0,314127987437,0,0,[],[]⟩
 else (if j < 118 then ⟨-133156509611,-7525608687725,0,0,96780491626,0,0,0,0,[],[]⟩
 else ⟨-151035962352,-8158115769178,-268220724384,35094938974,63920484245,0,99015423218,607172633668,0,[(8,106779791538)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-7155583347622,-1012724384940,579061494,63920484245,0,292131653690,0,0,[],[]⟩
 else ⟨0,-6738771938590,0,0,63920484245,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-7658736292827,-140379755895,35094938974,63920484245,0,99015423218,0,84870362759,[(8,35295099805)],[]⟩
 else (if j < 169 then ⟨-265736275776,0,-1466513780803,2513584699,63920484245,0,347185332148,0,0,[],[]⟩
 else ⟨-391669539102,0,0,24998892100,69546667933,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-452130901673,0,-594092539311,35075785862,63920484245,0,197975182565,0,0,[(7,17665982157)],[]⟩
 else ⟨-137895307287,-8099558207104,-1338634506090,2513584699,63920484245,0,301239816951,0,0,[],[]⟩)
 else (if j < 174 then ⟨-263828570613,-8031685925069,0,0,94545560033,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-218666973175,-8347190295885,-592537440125,22706501171,63920484245,0,99015423218,0,0,[(7,35295099805)],[]⟩
 else ⟨-10054338797,-7553763557444,-1210755231377,0,63920484245,0,261700645224,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-135987602124,-7507729234984,0,0,94545560033,0,0,0,0,[],[]⟩
 else ⟨-118103213036,-7902786424902,-338333989884,27252702563,63920484245,0,99015423218,58593101991,77028126348,[(7,52056275043)],[]⟩)
 else (if j < 181 then ⟨0,-7116628182136,-1082875956663,674827054,63920484245,0,240811042256,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-6906444514338,0,0,84879556213,0,0,0,0,[],[]⟩
 else ⟨0,-7530895324337,-210569633843,35094938974,63920484245,0,99015423218,0,84870362759,[(7,35295099805)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-463767122213,0,-1664544627240,0,63920484245,0,307906673586,0,0,[],[]⟩
 else ⟨-648430282259,0,0,31203236040,76868477670,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-463767122213,0,-1123689305841,8120341034,63920484245,0,99015423218,0,0,[(11,65986481361)],[]⟩
 else (if j < 229 then ⟨-335926153724,-8478393184876,-1536665352527,0,63920484245,0,246307252947,0,0,[],[]⟩
 else ⟨-417005366370,-8404291080445,0,0,95123720285,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-391691106664,-8704883603231,-664244111034,22649041836,63920484245,0,159836755147,0,0,[(7,36456822693)],[]⟩
 else ⟨-208085185234,-7957734382209,-1408786077814,0,63920484245,0,202134694664,0,0,[],[]⟩)
 else (if j < 234 then ⟨-266659663126,-8013806472328,0,0,92310628441,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-338180764988,-8609870729983,-536364836321,35056632750,63920484245,0,99015423218,1998399857612,0,[(6,35295099805)],[]⟩
 else ⟨-80244216745,-7524153615548,-1280906803100,8707803601,63920484245,0,204919810946,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-105061592506,-7543684996771,0,7060334574,79624110178,0,0,0,0,[],[]⟩
 else ⟨-210339796499,-8065258897263,-408485561608,35037479638,63977943581,0,99015423218,619622294080,84870362759,[(6,132759577965)],[]⟩)
 else (if j < 241 then ⟨0,-7100120696442,-1153027528387,0,63920484245,0,150095911288,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-6738771938590,0,0,63920484245,0,0,0,0,[],[]⟩
 else ⟨0,-7520340614752,-280606286894,35018326526,63920484245,0,99015423218,0,84793750311,[(6,35141874909),(11,153224896)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-661797968650,0,-1862575473677,10355272627,63920484245,0,290879455993,0,0,[],[]⟩
 else ⟨-864573709678,0,0,44151229465,63920484245,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-533957000161,-8882364009641,-1734696198964,0,63920484245,0,147890269446,0,0,[],[]⟩
 else (if j < 288 then ⟨-533957000161,-8750461063282,0,10355272627,63920484245,0,0,0,0,[],[]⟩
 else ⟨-422141136192,-8550569733529,-1606816924251,16044886878,63920484245,0,160379346710,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-406116031671,-8154665192124,0,0,63920484245,0,0,0,0,[],[]⟩
 else ⟨-287369659897,-8157458910523,-1478937649537,14902570985,63920484245,0,99015423218,0,0,[(8,35295099805)],[]⟩)
 else (if j < 294 then ⟨-278275063182,-7786685318761,0,0,63920484245,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-408179111816,-8600426900892,-606516408045,35037479638,63920484245,0,122739025389,9255083570,0,[(10,11571497634)],[]⟩
 else ⟨-280759511790,-8057270704683,-1351211599720,35094938974,63920484245,0,131764802652,0,0,[(9,2545720371)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-150434094693,-7656202315719,0,10355272627,63920484245,0,0,0,0,[],[]⟩
 else ⟨-280759511790,-8057270704683,-478790358227,35094938974,63920484245,0,99015423218,212077048620,84870362759,[(10,35295099805)],[]⟩)
 else (if j < 301 then ⟨0,-7512850403083,-1223370631230,35094938974,63920484245,0,99015423218,0,0,[(8,35295099805)],[]⟩
 else (if j < 302 then ⟨0,-6738771938590,0,0,63920484245,0,0,0,0,[],[]⟩
 else ⟨0,-7512850403083,-350949389738,35094938974,63920484245,0,99015423218,339611567318,84870362759,[(10,35295099805)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5025082911957,0,-2810419654359,134310523023,0,26445567172,727710681032,0,0,[],[]⟩
 else ⟨5780766804046,0,0,32245513871,231405592904,14715979539,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5144250057932,-3555674254971,-2012477582346,43964073703,88151845527,63920484245,414219380464,0,0,[],[]⟩
 else (if j < 344 then ⟨5221025214749,-2737129900389,0,5576495294,196408917089,63920484245,0,0,0,[],[]⟩
 else ⟨5211783814558,-3460301816464,-1952580546542,59040876668,75269646355,63920484245,359121128796,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨5348866183239,-2136647049613,0,0,186542208053,63920484245,0,0,0,[],[]⟩
 else ⟨5339624783048,-3084768509399,-1824739578053,59040876668,75269646355,63920484245,281524649524,0,0,[],[]⟩)
 else (if j < 352 then ⟨5476707151728,-1611816983601,0,5576495294,157473600082,63920484245,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5492659302706,-2595864222074,-1646511507225,52742488876,81568034147,63920484245,229434790327,0,0,[],[]⟩
 else ⟨5604548120218,-1023319760408,0,5576495294,135421865099,63920484245,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨5620500271196,-2197468709645,-1518670538736,52742488876,81568034147,63920484245,203940451113,0,0,[],[]⟩
 else ⟨5732389088707,-524870182997,0,5576495294,116376868898,63920484245,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-1863246788775,-1390829570246,52742488876,81568034147,63920484245,185615592670,0,0,[(10,133926087772)],[]⟩
 else (if j < 392 then ⟨0,-94750613474,0,2803187434,98703762691,63920484245,0,0,0,[],[]⟩
 else ⟨5549786216644,0,-2355906227620,52742488876,0,22058699801,585011127497,0,0,[(11,51309691280)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨5473769805646,0,0,36006312576,246156070704,16010388618,0,0,0,[],[]⟩
 else (if j < 397 then ⟨4952052915254,-4095674349078,-2283697753006,59715703723,74594819301,63920484245,577742766999,0,0,[],[]⟩
 else ⟨4629006779314,-2956657957180,0,0,182467678854,63920484245,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5079893883744,-3720141042014,-2155856784517,59715703723,74594819301,63920484245,427720968084,0,0,[],[]⟩
 else (if j < 404 then ⟨5219399322058,-2656778018733,0,5810380145,187812405280,63920484245,0,0,0,[],[]⟩
 else ⟨5207734852233,-3344607734950,-2028015816028,59715703723,74594819301,63920484245,309660711491,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨5348866183239,-2095800796686,0,4997433800,170463741641,63920484245,0,0,0,[],[]⟩
 else ⟨5335575820723,-2969074427886,-1900174847538,59715703723,74594819301,63920484245,223561997219,0,0,[],[]⟩)
 else (if j < 412 then ⟨5476707151728,-1477338916759,0,4997433800,145415540985,63920484245,0,0,0,[],[]⟩
 else (if j < 413 then ⟨5491309648598,-2468023253584,-1716701385173,52742488876,81568034147,63920484245,182442143771,0,0,[],[]⟩
 else ⟨5604548120218,-911526731801,0,4997433800,125632309825,63920484245,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨5654647340021,-1927640849422,-1571112055216,43868308143,90442214880,63920484245,176684707858,0,0,[],[]⟩
 else ⟨5732389088707,-455286207625,0,4997433800,106709744651,63920484245,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-1389446747590,-1443232780503,31120046833,103190476190,63920484245,130147394454,0,0,[(9,4163128569)],[]⟩
 else (if j < 452 then ⟨0,-735603715665,0,0,14145060460,63920484245,0,0,0,[],[]⟩
 else ⟨5130835390130,-3918794744739,-2408539275220,43964073703,70760816254,48245466673,627361521087,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨4675524949510,-3449434283377,0,0,182467678854,63920484245,0,0,0,[],[]⟩
 else ⟨5748007731417,-3498964676950,-2280660000507,43944920591,90365602432,17671832429,548743060762,0,0,[(10,92530378131)],[]⟩)
 else (if j < 460 then ⟨5093184246260,-3018515169454,0,4418372305,182467678854,63920484245,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5172157965448,-3442566744400,-2171333517963,52895713772,81414809251,57177106742,315154781324,0,0,[],[]⟩
 else ⟨5221025214749,-2382972099101,0,4418372305,163772632133,63920484245,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5291724789565,-3068872136085,-2043492549474,52895713772,81414809251,57636781429,181773141077,0,0,[(10,110204901783)],[]⟩
 else ⟨5348866183239,-1887551642660,0,4418372305,151028573825,63920484245,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨5293891701744,-2718473640283,-1915651580984,52895713772,81414809251,63920484245,110227437613,0,0,[(10,116217247911)],[]⟩
 else (if j < 472 then ⟨5476707151728,-1344251837164,0,4418372305,133496580612,63920484245,0,0,0,[],[]⟩
 else ⟨5529764045462,-1856799144691,-1769142901653,25887869965,108422653058,63920484245,112470675933,0,0,[(8,21839847090)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨5604548120218,-1629219547253,0,4418372305,9726688154,63920484245,0,0,0,[],[]⟩
 else ⟨5636676306480,-1595827699971,-1641263626940,31120046833,103190476190,63920484245,168569996774,0,0,[],[]⟩)
 else (if j < 480 then ⟨5732389088707,-912171260198,0,4418372305,9726688154,63920484245,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-901703804226,-1513384352227,5412762913,128897760110,63920484245,194446981492,0,0,[(2,720082304022)],[]⟩
 else ⟨0,-284985962816,0,0,14145060460,63920484245,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-2864253465383,-2478690846944,0,0,0,134310523023,0,0,[],[]⟩
 else ⟨4919603888925,-2538669871801,0,1079229000,0,63920484245,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-2444844766058,-2350811572230,0,0,0,134310523023,0,0,[],[]⟩
 else (if j < 520 then ⟨5051761773416,-2137924177088,0,0,0,63920484245,0,0,0,[],[]⟩
 else ⟨0,-2087706728780,-2222932297517,0,0,0,134310523023,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨5179602741906,-1752287688378,0,0,0,63920484245,0,0,0,[],[]⟩
 else ⟨0,-1762458234909,-2095053022804,0,0,0,134310523023,0,0,[],[]⟩)
 else (if j < 528 then ⟨5307443710395,-1366651199668,0,0,0,63920484245,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-1437209741037,-1967173748090,0,0,0,134310523023,0,0,[],[]⟩
 else ⟨5435284678884,-1581801370953,0,0,0,63920484245,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-1111961247166,-1839294473377,0,0,0,134310523023,0,0,[],[]⟩
 else ⟨5563125647374,-940412488684,0,0,0,63920484245,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-792319128161,-1711415198664,0,0,0,134310523023,0,0,[],[]⟩
 else (if j < 540 then ⟨5690966615863,-427410584861,0,0,0,63920484245,0,0,0,[],[]⟩
 else ⟨0,-511363873958,-1583535923950,0,0,0,134310523023,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,63920484245,0,0,0,[],[]⟩
 else ⟨4727895149132,-2564651133784,0,2161781583,0,63920484245,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-2357513108161,-2420963143954,0,0,0,134310523023,0,0,[],[]⟩
 else (if j < 580 then ⟨5925291803266,-2754478314376,0,10122205078,199646504075,14710047839,0,0,0,[],[]⟩
 else ⟨0,-1965472135158,-2293083869241,0,0,0,134310523023,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨6193079250137,-1770513675005,0,4291101812,70269209086,8878944573,0,0,0,[],[]⟩
 else ⟨0,-1640223641287,-2165204594527,0,0,0,134310523023,0,0,[],[]⟩)
 else (if j < 588 then ⟨5478805811799,-1256700735819,0,0,0,51842885277,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-1314975147415,-2037325319814,0,0,0,134310523023,0,0,[],[]⟩
 else ⟨5365094800937,-991840236785,0,0,43390191601,63920484245,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-989726653543,-1909446045101,0,0,0,134310523023,0,0,[],[]⟩
 else ⟨5492935769426,-606203748075,0,0,61136115985,63920484245,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-664478159672,-1781566770387,0,0,0,134310523023,0,0,[],[]⟩
 else (if j < 600 then ⟨5635343973334,-280955254204,0,0,77285504628,63192122474,0,0,0,[],[]⟩
 else ⟨0,-383522905468,-1653687495674,0,0,0,134310523023,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,76557142857,63920484245,0,0,0,[],[]⟩
 else ⟨6482426288091,-1892688695751,0,10479535984,0,0,0,0,0,[],[⟨1,2,122,77782579970⟩]⟩)
 else (if j < 641 then ⟨0,-1850772750938,-2363235440964,0,0,0,134310523023,0,0,[],[]⟩
 else (if j < 644 then ⟨6744320760517,-1267033415660,0,0,0,2360162175,0,0,0,[],[⟨1,2,122,86152115981⟩]⟩
 else ⟨0,-1517989047665,-2235356166251,0,0,0,134310523023,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨6554900769488,-1193654200711,0,0,0,4511230314,0,0,0,[],[⟨2,1,286,66550578789⟩]⟩
 else ⟨0,-1192740553793,-2107476891538,0,0,0,134310523023,0,0,[],[]⟩)
 else (if j < 652 then ⟨5418733494418,-878837191182,0,0,0,63920484245,0,0,0,[],[⟨2,1,286,41276190476⟩]⟩
 else (if j < 653 then ⟨0,-867492059921,-1979597616824,0,0,0,134310523023,0,0,[],[]⟩
 else ⟨5546574462907,-544615270312,0,0,0,63920484245,0,0,0,[],[⟨2,1,286,41276190476⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-542243566050,-1851718342111,0,0,0,134310523023,0,0,[],[]⟩
 else ⟨5934538596452,-195669396703,0,0,0,51650523629,0,0,0,[],[⟨2,1,286,46184174723⟩]⟩)
 else (if j < 661 then ⟨0,-255681936979,-1723839067398,0,0,0,134310523023,0,0,[],[]⟩
 else (if j < 701 then ⟨0,24918841824,0,0,0,63920484245,0,0,0,[],[⟨2,1,286,37136203333⟩]⟩
 else ⟨6539361698078,-1839899366814,0,0,28013119958,0,0,0,0,[],[⟨1,1,162,155976816723⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨6632240400853,-1471919493451,0,0,0,0,0,0,0,[],[⟨1,1,162,183989936681⟩]⟩
 else ⟨6765780980137,-1103939620088,0,0,3038278131,4511230314,0,0,0,[],[⟨1,1,162,176440428237⟩]⟩)
 else (if j < 717 then ⟨5600248352106,-792378000322,0,0,0,63920484245,0,0,0,[],[⟨1,1,162,123846169287⟩]⟩
 else (if j < 721 then ⟨6238149270783,-480816380556,0,0,165510500576,26032869807,0,0,0,[],[]⟩
 else ⟨0,-420934061483,0,0,166038520714,43665828949,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨6335648421992,-1839899366814,0,0,0,0,0,0,0,[],[⟨1,2,186,183989936681⟩]⟩
 else (if j < 769 then ⟨6229957332679,-1775585645784,0,0,0,0,0,0,0,[],[⟨1,2,186,214356551915⟩]⟩
 else ⟨6325455651478,-1706711045360,0,0,0,0,0,0,0,[],[⟨1,2,186,240099616472⟩]⟩))
 else (if j < 777 then ⟨5935328597921,-916342150942,0,0,0,0,0,0,0,[],[⟨1,2,186,200163068594⟩]⟩
 else (if j < 781 then ⟨6606269725900,-1068522567318,0,2721295986,0,7404904307,0,0,0,[],[⟨1,2,186,226831898999⟩]⟩
 else ⟨0,-742890832056,0,0,232547086275,0,0,0,0,[],[]⟩))))))))

def small35_clean46 : Book := ⟨35,true,false,40233221983322,-55451317802312,6025658098035,-872421241493,3273327497615,390551327776606,63920484245,14145060460,⟨78,22,11,1,0,0,1,0⟩,small35_clean46Rates⟩
def small35_clean46Root : AcrossRates := ⟨8000000000,0,1510934398403,217065601597,-1346628292779,1682628292779,1,46⟩

theorem small35_clean46_upper : weightedUpper small35_clean46 = -35895127313788 := by decide +kernel

theorem small35_clean46_private : PrivOK small35_clean46 := by
  have a : groups.all (fun p => (small35_clean46.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def small35_clean46Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem small35_clean46Test0 : small35_clean46Keys0.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem small35_clean46Test2 : small35_clean46Keys2.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem small35_clean46Test4 : small35_clean46Keys4.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem small35_clean46Test6 : small35_clean46Keys6.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem small35_clean46Test8 : small35_clean46Keys8.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem small35_clean46Test10 : small35_clean46Keys10.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem small35_clean46Test12 : small35_clean46Keys12.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem small35_clean46Test14 : small35_clean46Keys14.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem small35_clean46Test16 : small35_clean46Keys16.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem small35_clean46Test18 : small35_clean46Keys18.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem small35_clean46Test20 : small35_clean46Keys20.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem small35_clean46Test22 : small35_clean46Keys22.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem small35_clean46Test24 : small35_clean46Keys24.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem small35_clean46Test26 : small35_clean46Keys26.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem small35_clean46Test28 : small35_clean46Keys28.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem small35_clean46Test30 : small35_clean46Keys30.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem small35_clean46Test32 : small35_clean46Keys32.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem small35_clean46Test34 : small35_clean46Keys34.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem small35_clean46Test36 : small35_clean46Keys36.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem small35_clean46Test38 : small35_clean46Keys38.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem small35_clean46Test40 : small35_clean46Keys40.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem small35_clean46Test42 : small35_clean46Keys42.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem small35_clean46Test44 : small35_clean46Keys44.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem small35_clean46Test46 : small35_clean46Keys46.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem small35_clean46Test48 : small35_clean46Keys48.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem small35_clean46Test50 : small35_clean46Keys50.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem small35_clean46Test52 : small35_clean46Keys52.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem small35_clean46Test54 : small35_clean46Keys54.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem small35_clean46Test56 : small35_clean46Keys56.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem small35_clean46Test58 : small35_clean46Keys58.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem small35_clean46Test60 : small35_clean46Keys60.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem small35_clean46Test62 : small35_clean46Keys62.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem small35_clean46Test64 : small35_clean46Keys64.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem small35_clean46Test66 : small35_clean46Keys66.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem small35_clean46Test68 : small35_clean46Keys68.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem small35_clean46Test70 : small35_clean46Keys70.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem small35_clean46Test72 : small35_clean46Keys72.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem small35_clean46Test74 : small35_clean46Keys74.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem small35_clean46Test76 : small35_clean46Keys76.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem small35_clean46Test78 : small35_clean46Keys78.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem small35_clean46Test80 : small35_clean46Keys80.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem small35_clean46Test82 : small35_clean46Keys82.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem small35_clean46Test84 : small35_clean46Keys84.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem small35_clean46Test86 : small35_clean46Keys86.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem small35_clean46Test88 : small35_clean46Keys88.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem small35_clean46Test90 : small35_clean46Keys90.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem small35_clean46Test92 : small35_clean46Keys92.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem small35_clean46Test94 : small35_clean46Keys94.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem small35_clean46Test96 : small35_clean46Keys96.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem small35_clean46Test98 : small35_clean46Keys98.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem small35_clean46Test100 : small35_clean46Keys100.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem small35_clean46Test102 : small35_clean46Keys102.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem small35_clean46Test104 : small35_clean46Keys104.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem small35_clean46Test106 : small35_clean46Keys106.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem small35_clean46Test108 : small35_clean46Keys108.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem small35_clean46Test110 : small35_clean46Keys110.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem small35_clean46Test112 : small35_clean46Keys112.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem small35_clean46Test114 : small35_clean46Keys114.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem small35_clean46Test116 : small35_clean46Keys116.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem small35_clean46Test118 : small35_clean46Keys118.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem small35_clean46Test120 : small35_clean46Keys120.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem small35_clean46Test122 : small35_clean46Keys122.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem small35_clean46Test124 : small35_clean46Keys124.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem small35_clean46Test126 : small35_clean46Keys126.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem small35_clean46Test128 : small35_clean46Keys128.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem small35_clean46Test130 : small35_clean46Keys130.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem small35_clean46Test132 : small35_clean46Keys132.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem small35_clean46Test134 : small35_clean46Keys134.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem small35_clean46Test136 : small35_clean46Keys136.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem small35_clean46Test138 : small35_clean46Keys138.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem small35_clean46Test140 : small35_clean46Keys140.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem small35_clean46Test142 : small35_clean46Keys142.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem small35_clean46Test144 : small35_clean46Keys144.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem small35_clean46Test146 : small35_clean46Keys146.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem small35_clean46Test148 : small35_clean46Keys148.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem small35_clean46Test150 : small35_clean46Keys150.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem small35_clean46Test152 : small35_clean46Keys152.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem small35_clean46Test154 : small35_clean46Keys154.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem small35_clean46Test156 : small35_clean46Keys156.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem small35_clean46Test158 : small35_clean46Keys158.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel
private def small35_clean46Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem small35_clean46Test160 : small35_clean46Keys160.all (sevenTest true small35_clean46 small35_clean46Root) = true := by decide +kernel

theorem small35_clean46_checked : SevenChecked true small35_clean46 small35_clean46Root := by
  apply seven_of_test
  rw [show groups = small35_clean46Keys0 ++ small35_clean46Keys2 ++ small35_clean46Keys4 ++ small35_clean46Keys6 ++ small35_clean46Keys8 ++ small35_clean46Keys10 ++ small35_clean46Keys12 ++ small35_clean46Keys14 ++ small35_clean46Keys16 ++ small35_clean46Keys18 ++ small35_clean46Keys20 ++ small35_clean46Keys22 ++ small35_clean46Keys24 ++ small35_clean46Keys26 ++ small35_clean46Keys28 ++ small35_clean46Keys30 ++ small35_clean46Keys32 ++ small35_clean46Keys34 ++ small35_clean46Keys36 ++ small35_clean46Keys38 ++ small35_clean46Keys40 ++ small35_clean46Keys42 ++ small35_clean46Keys44 ++ small35_clean46Keys46 ++ small35_clean46Keys48 ++ small35_clean46Keys50 ++ small35_clean46Keys52 ++ small35_clean46Keys54 ++ small35_clean46Keys56 ++ small35_clean46Keys58 ++ small35_clean46Keys60 ++ small35_clean46Keys62 ++ small35_clean46Keys64 ++ small35_clean46Keys66 ++ small35_clean46Keys68 ++ small35_clean46Keys70 ++ small35_clean46Keys72 ++ small35_clean46Keys74 ++ small35_clean46Keys76 ++ small35_clean46Keys78 ++ small35_clean46Keys80 ++ small35_clean46Keys82 ++ small35_clean46Keys84 ++ small35_clean46Keys86 ++ small35_clean46Keys88 ++ small35_clean46Keys90 ++ small35_clean46Keys92 ++ small35_clean46Keys94 ++ small35_clean46Keys96 ++ small35_clean46Keys98 ++ small35_clean46Keys100 ++ small35_clean46Keys102 ++ small35_clean46Keys104 ++ small35_clean46Keys106 ++ small35_clean46Keys108 ++ small35_clean46Keys110 ++ small35_clean46Keys112 ++ small35_clean46Keys114 ++ small35_clean46Keys116 ++ small35_clean46Keys118 ++ small35_clean46Keys120 ++ small35_clean46Keys122 ++ small35_clean46Keys124 ++ small35_clean46Keys126 ++ small35_clean46Keys128 ++ small35_clean46Keys130 ++ small35_clean46Keys132 ++ small35_clean46Keys134 ++ small35_clean46Keys136 ++ small35_clean46Keys138 ++ small35_clean46Keys140 ++ small35_clean46Keys142 ++ small35_clean46Keys144 ++ small35_clean46Keys146 ++ small35_clean46Keys148 ++ small35_clean46Keys150 ++ small35_clean46Keys152 ++ small35_clean46Keys154 ++ small35_clean46Keys156 ++ small35_clean46Keys158 ++ small35_clean46Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, small35_clean46Test0, small35_clean46Test2, small35_clean46Test4, small35_clean46Test6, small35_clean46Test8, small35_clean46Test10, small35_clean46Test12, small35_clean46Test14, small35_clean46Test16, small35_clean46Test18, small35_clean46Test20, small35_clean46Test22, small35_clean46Test24, small35_clean46Test26, small35_clean46Test28, small35_clean46Test30, small35_clean46Test32, small35_clean46Test34, small35_clean46Test36, small35_clean46Test38, small35_clean46Test40, small35_clean46Test42, small35_clean46Test44, small35_clean46Test46, small35_clean46Test48, small35_clean46Test50, small35_clean46Test52, small35_clean46Test54, small35_clean46Test56, small35_clean46Test58, small35_clean46Test60, small35_clean46Test62, small35_clean46Test64, small35_clean46Test66, small35_clean46Test68, small35_clean46Test70, small35_clean46Test72, small35_clean46Test74, small35_clean46Test76, small35_clean46Test78, small35_clean46Test80, small35_clean46Test82, small35_clean46Test84, small35_clean46Test86, small35_clean46Test88, small35_clean46Test90, small35_clean46Test92, small35_clean46Test94, small35_clean46Test96, small35_clean46Test98, small35_clean46Test100, small35_clean46Test102, small35_clean46Test104, small35_clean46Test106, small35_clean46Test108, small35_clean46Test110, small35_clean46Test112, small35_clean46Test114, small35_clean46Test116, small35_clean46Test118, small35_clean46Test120, small35_clean46Test122, small35_clean46Test124, small35_clean46Test126, small35_clean46Test128, small35_clean46Test130, small35_clean46Test132, small35_clean46Test134, small35_clean46Test136, small35_clean46Test138, small35_clean46Test140, small35_clean46Test142, small35_clean46Test144, small35_clean46Test146, small35_clean46Test148, small35_clean46Test150, small35_clean46Test152, small35_clean46Test154, small35_clean46Test156, small35_clean46Test158, small35_clean46Test160]

end Erdos151.Order67.Master
