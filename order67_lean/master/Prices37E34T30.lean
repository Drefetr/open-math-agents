import order67_lean.master.SevenFront37

/-! Integer prices for H = 37 at 34 ≤ E ≤ 48. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p37_e34T30Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-61316848240,0,154521363228,0,321907692561,0,0,[],[]⟩
 else ⟨0,0,0,0,154521363228,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,154521363228,0,163138622385,337930668408,0,[(10,158769070175)],[]⟩
 else (if j < 57 then ⟨0,0,-705132233362,0,154521363228,0,321907692561,0,0,[],[]⟩
 else ⟨0,0,0,0,154521363228,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-309042726455,0,154521363228,0,234125409931,0,0,[(9,101665263853)],[]⟩
 else ⟨0,-595046824474,-61316848240,0,154521363228,0,321907692561,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,0,0,0,154521363228,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-595046824474,0,0,154521363228,0,154521363228,256716930654,0,[(9,167386329333)],[]⟩
 else ⟨-309042726455,0,-1348947618483,0,154521363228,0,321907692561,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-309042726455,0,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨-309042726455,0,-618085452910,0,154521363228,0,312944545649,0,0,[(8,72526839502)],[]⟩)
 else (if j < 117 then ⟨0,-1495067531609,-705132233362,0,154521363228,0,321907692561,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-1454457163855,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨0,-1495067531609,-309042726455,0,154521363228,0,223110997612,0,0,[(8,114373421835)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-286004098019,-61316848240,0,154521363228,0,321907692561,0,0,[],[]⟩
 else ⟨0,0,0,0,154521363228,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-286004098019,0,0,154521363228,0,154521363228,89330601321,0,[(8,167386329333)],[]⟩
 else (if j < 169 then ⟨-618085452910,0,-1992763003605,0,154521363228,0,321907692561,0,0,[],[]⟩
 else ⟨-618085452910,0,0,0,154521363228,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-618085452910,0,-927128179365,0,154521363228,0,413604250707,0,0,[(8,30680257168)],[]⟩
 else ⟨-309042726455,-2928633969739,-1348947618483,0,154521363228,0,321907692561,0,0,[],[]⟩)
 else (if j < 174 then ⟨-309042726455,-2928633969739,0,0,154521363228,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-309042726455,-2928633969739,-618085452910,0,154521363228,0,288067479600,0,0,[(10,58021471601)],[]⟩
 else ⟨0,-1454457163855,-705132233362,0,154521363228,0,321907692561,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-1454457163855,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨0,-1454457163855,-309042726455,0,154521363228,0,202035177808,0,0,[(7,130712482097)],[]⟩)
 else (if j < 181 then ⟨0,0,-135312816347,0,154521363228,0,321907692561,0,0,[],[]⟩
 else (if j < 182 then ⟨0,0,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨0,0,0,0,154521363228,0,154521363228,0,0,[(7,166033076031),(10,1353253302)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-927128179365,0,-2636578388727,0,154521363228,0,321907692561,0,0,[],[]⟩
 else ⟨-927128179365,0,0,0,154521363228,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-927128179365,0,-1236170905820,0,154521363228,0,600574616035,89330601321,0,[],[]⟩
 else (if j < 229 then ⟨-618085452910,-3851076121215,-1992763003605,0,154521363228,0,321907692561,0,0,[],[]⟩
 else ⟨-618085452910,-3851076121215,0,0,154521363228,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-618085452910,-3851076121215,-927128179365,0,154521363228,0,422932000350,0,0,[(8,30680257168)],[]⟩
 else ⟨-309042726455,-2928633969739,-1348947618483,0,154521363228,0,321907692561,0,0,[],[]⟩)
 else (if j < 234 then ⟨-309042726455,-2928633969739,0,0,154521363228,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-309042726455,-2928633969739,-618085452910,0,154521363228,0,272050026682,0,0,[(6,96702452669)],[]⟩
 else ⟨0,-1454457163855,-779128201468,0,154521363228,0,321907692561,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1454457163855,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨0,-1454457163855,-309042726455,0,154521363228,0,187577207861,0,0,[(6,99321986329),(7,35008498371)],[]⟩)
 else (if j < 241 then ⟨0,0,-209308784453,0,154521363228,0,321907692561,0,0,[],[]⟩
 else (if j < 242 then ⟨0,0,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨0,0,0,0,154521363228,0,155181425192,0,0,[(6,166726267368)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-1236170905820,0,-3280393773848,0,154521363228,0,321907692561,0,0,[],[]⟩
 else ⟨-1236170905820,0,0,0,154521363228,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-927128179365,-5272085471126,-2636578388727,0,154521363228,0,321907692561,0,0,[],[]⟩
 else (if j < 288 then ⟨-927128179365,-5272085471126,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨-618085452910,-4295805100540,-1992763003605,0,154521363228,0,321907692561,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-618085452910,-4295805100540,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨-309042726455,-2928633969739,-1422943586590,0,154521363228,0,321907692561,0,0,[],[]⟩)
 else (if j < 294 then ⟨-309042726455,-2928633969739,0,0,154521363228,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-309042726455,-2928633969739,-618085452910,0,154521363228,0,225511049125,457747686454,0,[(10,96396643436)],[]⟩
 else ⟨0,-1454457163855,-853124169575,0,154521363228,0,321907692561,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-1454457163855,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨0,-1454457163855,-309042726455,0,154521363228,0,154521363228,906867854867,0,[(10,167386329333)],[]⟩)
 else (if j < 301 then ⟨0,0,-283304752560,0,154521363228,0,321907692561,0,0,[],[]⟩
 else (if j < 302 then ⟨0,0,0,0,154521363228,0,0,0,0,[],[]⟩
 else ⟨0,0,0,0,154521363228,0,154521363228,646091164307,0,[(10,167386329333)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-8802002059735,0,-6879203633953,277098553432,44809139128,0,865525889776,0,0,[],[]⟩
 else ⟨-14367413498453,0,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-10965301144920,-18657426286246,-5617302795921,277098553432,44809139128,154521363228,482105264889,0,0,[],[]⟩
 else (if j < 344 then ⟨-1236170905820,-69255370541649,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-8555640896826,-11853579729076,-841148203465,14521363228,291538229807,154521363228,675999196466,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-927128179365,-30499728216660,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-8279553738893,-10917059169852,-322289115386,18640809293,257090311834,154521363228,485757730044,0,0,[(2,63970497971)],[]⟩)
 else (if j < 352 then ⟨-3754589974333,-19883866064103,0,11519314218,0,154521363228,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-8117368410522,-10293768641920,-86675087973,36997984053,249044940228,154521363228,378663907680,0,0,[(2,94527597843)],[]⟩
 else ⟨-3445547247877,-12558525788123,0,11519314218,0,154521363228,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨-7808325684067,-9303334618779,222367638482,36997984053,240999568623,154521363228,322854904707,0,0,[(10,43374114303)],[]⟩
 else ⟨-3136504521422,-7679704531953,0,11519314218,0,154521363228,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-8406865242769,531410364937,36997984053,248614971538,154521363228,166656020509,0,0,[(2,310964179828)],[]⟩
 else (if j < 392 then ⟨0,-4576251509700,0,0,0,154521363228,0,0,0,[],[]⟩
 else ⟨-9469517899217,0,-8329583523385,321907692561,0,0,1322724147463,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-41303137729918,0,0,4931110171398,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-8802002059735,-19499330795153,-6879203633953,277098553432,44809139128,0,571225777439,0,0,[],[]⟩
 else ⟨-1545213632275,-62515799197069,0,0,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-8516170905820,-12376014246978,-1371446155365,0,321907692561,140000000000,744387175674,0,0,[],[]⟩
 else (if j < 404 then ⟨-1236170905820,-27708985270825,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-8555640896826,-11753322444479,-872844402518,14521363228,307386329333,154521363228,583128830293,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨-4063632700788,-17250023773483,0,11519314218,0,154521363228,0,0,0,[],[]⟩
 else ⟨-8208737153763,-10666593982698,-299501161690,12943820869,281498687596,152943820869,410751215685,0,0,[(10,14117793607)],[]⟩)
 else (if j < 412 then ⟨-3754589974333,-11812665433385,0,11519314218,0,154521363228,0,0,0,[],[]⟩
 else (if j < 413 then ⟨-8041106010867,-10101987633109,-48543888145,27465184096,294442508464,154521363228,295615500135,0,0,[(2,141058381853)],[]⟩
 else ⟨-3445547247877,-7682633338745,0,11519314218,0,154521363228,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨-7808325684067,-9293285039000,222367638482,36997984053,284909708508,154521363228,164636246532,0,0,[(2,223782727348)],[]⟩
 else ⟨-3136504521422,-4806264366833,0,11519314218,0,154521363228,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-7833151468749,679402301150,0,321907692561,154521363228,154521363228,0,0,[(2,271241026843)],[]⟩
 else (if j < 452 then ⟨0,-2440015579743,0,0,0,154521363228,0,0,0,[],[]⟩
 else ⟨-9111044786190,-20779709825985,-7523019019075,277098553432,44809139128,0,1007019658066,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-1854256358730,-55158142399579,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-6585213632275,-13217918755886,-2530647995812,0,299600920224,0,687219447374,0,0,[],[]⟩)
 else (if j < 460 then ⟨-1545213632275,-24609199598535,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-8516170905820,-12212364564275,-1371446155365,0,321907692561,140000000000,489208822660,0,0,[],[]⟩
 else ⟨-1236170905820,-14233523513883,0,0,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-8497555443915,-11328288223680,-669545317333,0,321907692561,154521363228,331533532969,0,0,[],[]⟩
 else ⟨-927128179365,-8901164108330,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-8188512717460,-10386126430175,-247725878215,0,321907692561,154521363228,210909719559,0,0,[(2,110997973002)],[]⟩
 else (if j < 472 then ⟨-3754589974333,-7193945054955,0,11519314218,0,154521363228,0,0,0,[],[]⟩
 else ⟨-7879469991005,-9443964636670,61316848240,0,321907692561,154521363228,154521363228,0,0,[(2,213566921609)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨-3445547247877,-4898705039159,0,11519314218,0,154521363228,0,0,0,[],[]⟩
 else ⟨-7570427264550,-8501802843165,370359574695,0,321907692561,154521363228,228756820306,0,0,[(2,103854697509)],[]⟩)
 else (if j < 480 then ⟨-2860040980190,-2493799727969,0,0,0,143002049009,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-7425213632275,679402301150,0,299503122997,154521363228,375364209927,0,0,[(5,24542472841)],[]⟩
 else ⟨0,-1047838632275,0,0,0,154521363228,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-6894256358730,-14190749703174,-3822875827534,0,0,0,321907692561,0,0,[],[]⟩
 else ⟨-19145252354862,-58783737691570,0,2161374499517,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-6585213632275,-13032674892132,-3190136756949,0,0,0,321907692561,0,0,[],[]⟩
 else (if j < 520 then ⟨-1545213632275,-12906999732356,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-6276170905820,-12005526519470,-2692906813872,0,0,0,321907692561,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨-1236170905820,-8195792635412,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-5967128179365,-10978378146809,-2195676870795,0,0,0,321907692561,0,0,[],[]⟩)
 else (if j < 528 then ⟨-927128179365,-5253451286664,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-5658085452910,-9951229774147,-1698446927718,0,0,0,321907692561,0,0,[],[]⟩
 else ⟨-3754589974333,-4581464802668,0,11519314218,0,154521363228,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-5349042726455,-8924081401486,-1201216984642,0,0,0,321907692561,0,0,[],[]⟩
 else ⟨-3169083706645,-2656759912373,0,0,0,143002049009,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-5040000000000,-7827418189997,-703987041565,0,0,0,321907692561,0,0,[],[]⟩
 else (if j < 540 then ⟨-3113465892986,-1297751704034,0,0,0,154521363228,0,0,0,[],[]⟩
 else ⟨0,-6836984166856,-206757098488,0,0,0,321907692561,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-89478784245,0,0,0,154521363228,0,0,0,[],[]⟩
 else ⟨-26031611981440,-79504221730869,0,3022169452839,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-6585213632275,-13033180991477,-3264132725055,0,0,0,321907692561,0,0,[],[]⟩
 else (if j < 580 then ⟨-3630283724739,-12008391268869,0,260633761558,0,0,0,0,0,[],[]⟩
 else ⟨-6276170905820,-11820282655716,-2766902781978,0,0,0,321907692561,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨-1277546682785,-4658334451108,0,5171972121,0,0,0,0,0,[],[]⟩
 else ⟨-5967128179365,-10793134283055,-2269672838902,0,0,0,321907692561,0,0,[],[]⟩)
 else (if j < 588 then ⟨-4063632700788,-3770827604589,0,11519314218,190937292412,154521363228,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-5658085452910,-9765985910393,-1772442895825,0,0,0,321907692561,0,0,[],[]⟩
 else ⟨-3731551345896,-2667010572655,0,0,112938448362,154521363228,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-5349042726455,-8738837537732,-1275212952748,0,0,0,321907692561,0,0,[],[]⟩
 else ⟨-3422508619441,-1770541196645,0,0,199941401643,154521363228,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-5040000000000,-7635052784654,-777983009671,0,0,0,321907692561,0,0,[],[]⟩
 else (if j < 600 then ⟨-3113465892986,-874071820635,0,0,282514547090,154521363228,0,0,0,[],[]⟩
 else ⟨0,-6591665250950,-280753066595,0,0,0,321907692561,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-22397555375,0,0,293713324778,154521363228,0,0,0,[],[]⟩
 else ⟨-1176226999308,-10674833393778,0,222364489663,0,0,0,0,0,[],[⟨1,2,122,357983758378⟩]⟩)
 else (if j < 641 then ⟨-6276170905820,-11875612279781,-2840898750085,0,0,0,321907692561,0,0,[],[]⟩
 else (if j < 644 then ⟨-26206153341,-3514385981367,0,0,0,0,0,0,0,[],[⟨1,2,122,201660792080⟩]⟩
 else ⟨-5967128179365,-10656638408517,-2343668807008,0,0,0,321907692561,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨540250074041,-2373449671478,0,0,0,0,0,0,0,[],[⟨1,2,122,244563042234⟩]⟩
 else ⟨-5658085452910,-9580742046639,-1846438863932,0,0,0,321907692561,0,0,[],[]⟩)
 else (if j < 652 then ⟨-2350212582176,-1823508318891,0,0,0,136755209544,0,0,0,[],[⟨1,2,122,167162843604⟩]⟩
 else (if j < 653 then ⟨-5349042726455,-8553593673978,-1349208920855,0,0,0,321907692561,0,0,[],[]⟩
 else ⟨-2055927421583,-1449904724373,0,0,0,109065177888,0,0,0,[],[⟨2,1,286,144806287546⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-5040000000000,-7449808920900,-851978977778,0,0,0,321907692561,0,0,[],[]⟩
 else ⟨-1921254215324,-564680401156,0,0,0,119764003347,0,0,0,[],[⟨2,1,286,130394710807⟩,⟨1,1,136,27613906400⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,-354749034701,0,0,0,321907692561,0,0,[],[]⟩
 else (if j < 701 then ⟨0,211984324072,0,0,0,122659457953,0,0,0,[],[⟨2,1,286,114419643198⟩,⟨1,1,136,57672297082⟩]⟩
 else ⟨-152421239034,-4671369683467,0,0,0,0,0,0,0,[],[⟨1,2,156,242550095877⟩,⟨1,1,162,218670979861⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨97462561335,-3768647174020,0,0,0,0,0,0,0,[],[⟨1,2,156,41214473598⟩,⟨1,1,162,429866423155⟩]⟩
 else ⟨306031152879,-2790395005082,0,0,0,0,0,0,0,[],[⟨1,1,162,462058302894⟩]⟩)
 else (if j < 717 then ⟨-1167027442687,-1884323587010,0,0,0,81824841352,0,0,0,[],[⟨1,1,162,389256055401⟩]⟩
 else (if j < 721 then ⟨-313763856546,-942161793505,0,0,0,57087529548,0,0,0,[],[⟨1,1,162,413993367205⟩]⟩
 else ⟨0,-591190798853,0,0,344315874038,92621931877,0,0,0,[],[⟨1,1,162,76636380416⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-1236170905820,-4718422598916,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-670980494190,-5009946315837,0,0,0,0,0,0,0,[],[⟨1,2,186,599154739340⟩]⟩
 else ⟨-625428919380,-4526656083769,0,0,0,0,0,0,0,[],[⟨1,2,186,643069931281⟩]⟩))
 else (if j < 777 then ⟨-444343819577,-3817476643380,0,0,0,0,0,0,0,[],[⟨1,2,186,664396202389⟩]⟩
 else (if j < 781 then ⟨-411951928519,-3187339184030,0,0,0,0,0,0,0,[],[⟨1,2,186,710504674956⟩]⟩
 else ⟨0,-2113308672215,0,30702579784,0,0,0,0,0,[],[⟨1,2,186,609486935632⟩]⟩))))))))

def p37_e34T30 : Book := ⟨37,true,false,97540654529101,-134320324155935,0,1311076881586,8907912811209,429931929473414,154521363228,0,⟨106,22,8,1,0,0,0,0⟩,p37_e34T30Rates⟩
def p37_e34T30Root : AcrossRates := ⟨0,0,-14028255919970,0,-336581689080,336581689080,0,48⟩
def p37_e34T30Exterior : FrontRates := ⟨20000000000,396581689080,0,0⟩

theorem p37_e34T30_upper : weightedUpper p37_e34T30 = -20949622341497 := by decide +kernel

theorem p37_e34T30_private : PrivOK p37_e34T30 := by
  have a : groups.all (fun p => (p37_e34T30.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p37_e34T30Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p37_e34T30Test0 : p37_e34T30Keys0.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p37_e34T30Test2 : p37_e34T30Keys2.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p37_e34T30Test4 : p37_e34T30Keys4.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p37_e34T30Test6 : p37_e34T30Keys6.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p37_e34T30Test8 : p37_e34T30Keys8.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p37_e34T30Test10 : p37_e34T30Keys10.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p37_e34T30Test12 : p37_e34T30Keys12.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p37_e34T30Test14 : p37_e34T30Keys14.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p37_e34T30Test16 : p37_e34T30Keys16.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p37_e34T30Test18 : p37_e34T30Keys18.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p37_e34T30Test20 : p37_e34T30Keys20.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p37_e34T30Test22 : p37_e34T30Keys22.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p37_e34T30Test24 : p37_e34T30Keys24.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p37_e34T30Test26 : p37_e34T30Keys26.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p37_e34T30Test28 : p37_e34T30Keys28.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p37_e34T30Test30 : p37_e34T30Keys30.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p37_e34T30Test32 : p37_e34T30Keys32.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p37_e34T30Test34 : p37_e34T30Keys34.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p37_e34T30Test36 : p37_e34T30Keys36.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p37_e34T30Test38 : p37_e34T30Keys38.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p37_e34T30Test40 : p37_e34T30Keys40.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p37_e34T30Test42 : p37_e34T30Keys42.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p37_e34T30Test44 : p37_e34T30Keys44.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p37_e34T30Test46 : p37_e34T30Keys46.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p37_e34T30Test48 : p37_e34T30Keys48.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p37_e34T30Test50 : p37_e34T30Keys50.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p37_e34T30Test52 : p37_e34T30Keys52.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p37_e34T30Test54 : p37_e34T30Keys54.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p37_e34T30Test56 : p37_e34T30Keys56.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p37_e34T30Test58 : p37_e34T30Keys58.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p37_e34T30Test60 : p37_e34T30Keys60.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p37_e34T30Test62 : p37_e34T30Keys62.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p37_e34T30Test64 : p37_e34T30Keys64.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p37_e34T30Test66 : p37_e34T30Keys66.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p37_e34T30Test68 : p37_e34T30Keys68.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p37_e34T30Test70 : p37_e34T30Keys70.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p37_e34T30Test72 : p37_e34T30Keys72.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p37_e34T30Test74 : p37_e34T30Keys74.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p37_e34T30Test76 : p37_e34T30Keys76.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p37_e34T30Test78 : p37_e34T30Keys78.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p37_e34T30Test80 : p37_e34T30Keys80.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p37_e34T30Test82 : p37_e34T30Keys82.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p37_e34T30Test84 : p37_e34T30Keys84.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p37_e34T30Test86 : p37_e34T30Keys86.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p37_e34T30Test88 : p37_e34T30Keys88.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p37_e34T30Test90 : p37_e34T30Keys90.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p37_e34T30Test92 : p37_e34T30Keys92.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p37_e34T30Test94 : p37_e34T30Keys94.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p37_e34T30Test96 : p37_e34T30Keys96.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p37_e34T30Test98 : p37_e34T30Keys98.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p37_e34T30Test100 : p37_e34T30Keys100.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p37_e34T30Test102 : p37_e34T30Keys102.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p37_e34T30Test104 : p37_e34T30Keys104.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p37_e34T30Test106 : p37_e34T30Keys106.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p37_e34T30Test108 : p37_e34T30Keys108.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p37_e34T30Test110 : p37_e34T30Keys110.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p37_e34T30Test112 : p37_e34T30Keys112.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p37_e34T30Test114 : p37_e34T30Keys114.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p37_e34T30Test116 : p37_e34T30Keys116.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p37_e34T30Test118 : p37_e34T30Keys118.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p37_e34T30Test120 : p37_e34T30Keys120.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p37_e34T30Test122 : p37_e34T30Keys122.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p37_e34T30Test124 : p37_e34T30Keys124.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p37_e34T30Test126 : p37_e34T30Keys126.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p37_e34T30Test128 : p37_e34T30Keys128.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p37_e34T30Test130 : p37_e34T30Keys130.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p37_e34T30Test132 : p37_e34T30Keys132.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p37_e34T30Test134 : p37_e34T30Keys134.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p37_e34T30Test136 : p37_e34T30Keys136.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p37_e34T30Test138 : p37_e34T30Keys138.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p37_e34T30Test140 : p37_e34T30Keys140.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p37_e34T30Test142 : p37_e34T30Keys142.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p37_e34T30Test144 : p37_e34T30Keys144.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p37_e34T30Test146 : p37_e34T30Keys146.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p37_e34T30Test148 : p37_e34T30Keys148.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p37_e34T30Test150 : p37_e34T30Keys150.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p37_e34T30Test152 : p37_e34T30Keys152.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p37_e34T30Test154 : p37_e34T30Keys154.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p37_e34T30Test156 : p37_e34T30Keys156.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p37_e34T30Test158 : p37_e34T30Keys158.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel
private def p37_e34T30Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p37_e34T30Test160 : p37_e34T30Keys160.all (sevenFront37Test p37_e34T30 p37_e34T30Root p37_e34T30Exterior) = true := by decide +kernel

theorem p37_e34T30_checked : SevenFront37Checked p37_e34T30 p37_e34T30Root p37_e34T30Exterior := by
  apply sevenFront37_of_test
  rw [show groups = p37_e34T30Keys0 ++ p37_e34T30Keys2 ++ p37_e34T30Keys4 ++ p37_e34T30Keys6 ++ p37_e34T30Keys8 ++ p37_e34T30Keys10 ++ p37_e34T30Keys12 ++ p37_e34T30Keys14 ++ p37_e34T30Keys16 ++ p37_e34T30Keys18 ++ p37_e34T30Keys20 ++ p37_e34T30Keys22 ++ p37_e34T30Keys24 ++ p37_e34T30Keys26 ++ p37_e34T30Keys28 ++ p37_e34T30Keys30 ++ p37_e34T30Keys32 ++ p37_e34T30Keys34 ++ p37_e34T30Keys36 ++ p37_e34T30Keys38 ++ p37_e34T30Keys40 ++ p37_e34T30Keys42 ++ p37_e34T30Keys44 ++ p37_e34T30Keys46 ++ p37_e34T30Keys48 ++ p37_e34T30Keys50 ++ p37_e34T30Keys52 ++ p37_e34T30Keys54 ++ p37_e34T30Keys56 ++ p37_e34T30Keys58 ++ p37_e34T30Keys60 ++ p37_e34T30Keys62 ++ p37_e34T30Keys64 ++ p37_e34T30Keys66 ++ p37_e34T30Keys68 ++ p37_e34T30Keys70 ++ p37_e34T30Keys72 ++ p37_e34T30Keys74 ++ p37_e34T30Keys76 ++ p37_e34T30Keys78 ++ p37_e34T30Keys80 ++ p37_e34T30Keys82 ++ p37_e34T30Keys84 ++ p37_e34T30Keys86 ++ p37_e34T30Keys88 ++ p37_e34T30Keys90 ++ p37_e34T30Keys92 ++ p37_e34T30Keys94 ++ p37_e34T30Keys96 ++ p37_e34T30Keys98 ++ p37_e34T30Keys100 ++ p37_e34T30Keys102 ++ p37_e34T30Keys104 ++ p37_e34T30Keys106 ++ p37_e34T30Keys108 ++ p37_e34T30Keys110 ++ p37_e34T30Keys112 ++ p37_e34T30Keys114 ++ p37_e34T30Keys116 ++ p37_e34T30Keys118 ++ p37_e34T30Keys120 ++ p37_e34T30Keys122 ++ p37_e34T30Keys124 ++ p37_e34T30Keys126 ++ p37_e34T30Keys128 ++ p37_e34T30Keys130 ++ p37_e34T30Keys132 ++ p37_e34T30Keys134 ++ p37_e34T30Keys136 ++ p37_e34T30Keys138 ++ p37_e34T30Keys140 ++ p37_e34T30Keys142 ++ p37_e34T30Keys144 ++ p37_e34T30Keys146 ++ p37_e34T30Keys148 ++ p37_e34T30Keys150 ++ p37_e34T30Keys152 ++ p37_e34T30Keys154 ++ p37_e34T30Keys156 ++ p37_e34T30Keys158 ++ p37_e34T30Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p37_e34T30Test0, p37_e34T30Test2, p37_e34T30Test4, p37_e34T30Test6, p37_e34T30Test8, p37_e34T30Test10, p37_e34T30Test12, p37_e34T30Test14, p37_e34T30Test16, p37_e34T30Test18, p37_e34T30Test20, p37_e34T30Test22, p37_e34T30Test24, p37_e34T30Test26, p37_e34T30Test28, p37_e34T30Test30, p37_e34T30Test32, p37_e34T30Test34, p37_e34T30Test36, p37_e34T30Test38, p37_e34T30Test40, p37_e34T30Test42, p37_e34T30Test44, p37_e34T30Test46, p37_e34T30Test48, p37_e34T30Test50, p37_e34T30Test52, p37_e34T30Test54, p37_e34T30Test56, p37_e34T30Test58, p37_e34T30Test60, p37_e34T30Test62, p37_e34T30Test64, p37_e34T30Test66, p37_e34T30Test68, p37_e34T30Test70, p37_e34T30Test72, p37_e34T30Test74, p37_e34T30Test76, p37_e34T30Test78, p37_e34T30Test80, p37_e34T30Test82, p37_e34T30Test84, p37_e34T30Test86, p37_e34T30Test88, p37_e34T30Test90, p37_e34T30Test92, p37_e34T30Test94, p37_e34T30Test96, p37_e34T30Test98, p37_e34T30Test100, p37_e34T30Test102, p37_e34T30Test104, p37_e34T30Test106, p37_e34T30Test108, p37_e34T30Test110, p37_e34T30Test112, p37_e34T30Test114, p37_e34T30Test116, p37_e34T30Test118, p37_e34T30Test120, p37_e34T30Test122, p37_e34T30Test124, p37_e34T30Test126, p37_e34T30Test128, p37_e34T30Test130, p37_e34T30Test132, p37_e34T30Test134, p37_e34T30Test136, p37_e34T30Test138, p37_e34T30Test140, p37_e34T30Test142, p37_e34T30Test144, p37_e34T30Test146, p37_e34T30Test148, p37_e34T30Test150, p37_e34T30Test152, p37_e34T30Test154, p37_e34T30Test156, p37_e34T30Test158, p37_e34T30Test160]

end Erdos151.Order67.Master
