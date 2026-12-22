import order67_lean.master.Width38

/-! Integer prices for H = 38 at 34 ≤ E ≤ 50. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p38_e34T28W1282Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,25206647875,0,288820953723,0,0,[],[]⟩
 else ⟨0,0,0,0,25206647875,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,25206647875,0,25206647875,651834681700,0,[(10,263614305848)],[]⟩
 else (if j < 57 then ⟨0,0,-50413295750,0,25206647875,0,288820953723,0,0,[],[]⟩
 else ⟨0,0,0,0,25206647875,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-50413295750,0,25206647875,0,25206647875,915448987549,0,[(9,263614305848)],[]⟩
 else ⟨0,-13113566784150,0,0,25206647875,0,288820953723,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-13012740192651,0,0,25206647875,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-13113566784150,0,0,25206647875,0,25676146180,383994891104,0,[(9,263144807543)],[]⟩
 else ⟨-50413295750,0,-100826591499,0,25206647875,0,190746651530,0,0,[(5,98074302194)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-50413295750,0,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨-50413295750,0,-100826591499,0,25206647875,0,211722313088,0,0,[(8,116231394174)],[]⟩)
 else (if j < 117 then ⟨0,-14577602802421,-50413295750,0,25206647875,0,143449507628,0,0,[(7,145371446095)],[]⟩
 else (if j < 118 then ⟨0,-14577602802421,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨0,-14577602802421,-50413295750,0,25206647875,0,96788323559,79181276227,0,[(8,192032630164)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-13063153488401,0,0,25206647875,0,288820953723,0,0,[],[]⟩
 else ⟨0,-13012740192651,0,0,25206647875,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-13063153488401,0,0,25206647875,0,27922017760,102883110925,0,[(8,260898935964)],[]⟩
 else (if j < 169 then ⟨-100826591499,0,-188096987977,0,25206647875,0,288820953723,0,0,[],[]⟩
 else ⟨-100826591499,0,0,0,25206647875,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-100826591499,0,-151239887249,0,25206647875,0,344287781417,0,0,[],[]⟩
 else ⟨-50413295750,-16142465412191,-100826591499,0,25206647875,0,190746651530,0,0,[(5,98074302194)],[]⟩)
 else (if j < 174 then ⟨-50413295750,-16142465412191,0,0,25206647875,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-50413295750,-16142465412191,-100826591499,0,25206647875,0,155985074667,0,0,[(7,132835879056)],[]⟩
 else ⟨0,-14577602802421,-50413295750,0,25206647875,0,288820953723,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-14577602802421,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨0,-14577602802421,-50413295750,0,25206647875,0,76365005871,30111869877,0,[(7,212455947852)],[]⟩)
 else (if j < 181 then ⟨0,-13012740192651,0,0,25206647875,0,381899523313,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-13012740192651,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨0,-13012740192651,0,0,25206647875,0,25206647875,0,0,[(7,263614305848)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-151239887249,0,-765738895423,0,25206647875,0,820089633780,0,0,[],[]⟩
 else ⟨-151239887249,0,0,0,25206647875,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-151239887249,0,-201653182998,0,25206647875,0,580965375715,124606070003,0,[],[]⟩
 else (if j < 229 then ⟨-100826591499,-16945874190706,-188096987977,0,25206647875,0,288820953723,0,0,[],[]⟩
 else ⟨-100826591499,-16945874190706,0,0,25206647875,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-1075474739623,-16945874190706,-151239887249,0,25206647875,0,288820953723,0,0,[],[]⟩
 else ⟨-50413295750,-16142465412191,-100826591499,0,25206647875,0,125363783400,0,0,[(3,163457170323)],[]⟩)
 else (if j < 234 then ⟨-50413295750,-16142465412191,0,0,25206647875,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-50413295750,-16142465412191,-100826591499,0,25206647875,0,161887299556,0,0,[(6,126933654167)],[]⟩
 else ⟨0,-14577602802421,-237905061442,0,25206647875,0,288820953723,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-14577602802421,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨0,-14577602802421,-50413295750,0,25206647875,0,55553827546,0,0,[(6,175790118155),(7,57477008022)],[]⟩)
 else (if j < 241 then ⟨0,-13012740192651,0,0,25206647875,0,257284465598,0,0,[(6,257471455727)],[]⟩
 else (if j < 242 then ⟨0,-13012740192651,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨0,-13012740192651,0,0,25206647875,0,25206647875,0,0,[(6,330718062797)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-201653182998,0,-1343380802870,0,25206647875,0,882145478779,0,0,[],[]⟩
 else ⟨-201653182998,0,0,0,25206647875,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-151239887249,-18130009884848,-765738895423,0,25206647875,0,639226658112,0,0,[],[]⟩
 else (if j < 288 then ⟨-151239887249,-18130009884848,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨-100826591499,-16945874190706,-188096987977,0,25206647875,0,464173860880,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-100826591499,-16945874190706,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨-50413295750,-16142465412191,-100826591499,0,25206647875,0,150321237716,0,0,[(3,163457170323)],[]⟩)
 else (if j < 294 then ⟨-50413295750,-16142465412191,0,0,25206647875,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-50413295750,-16142465412191,-100826591499,0,25206647875,0,115338630826,804972075587,0,[(10,173482322898)],[]⟩
 else ⟨0,-14577602802421,-50413295750,0,25206647875,0,25206647875,0,0,[(3,36857100728),(4,226757205120)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-14577602802421,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨0,-14577602802421,-50413295750,0,25206647875,0,25206647875,1179063293397,0,[(10,263614305848)],[]⟩)
 else (if j < 301 then ⟨0,-13104574874351,0,0,25206647875,0,25206647875,0,0,[(5,294528939218)],[]⟩
 else (if j < 302 then ⟨0,-13104574874351,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨0,-13104574874351,0,0,25206647875,0,25206647875,724018719972,0,[(10,263614305848)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5501940765818,0,-6243757780764,288820953723,0,0,1200345605443,0,0,[],[]⟩
 else ⟨12485169668803,0,0,45917340850,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨6446714614640,-14192017714113,-3785052299138,177025884589,46171234017,0,785345191902,0,0,[],[]⟩
 else (if j < 344 then ⟨12535582964552,-6318160281752,0,45917340850,514442860435,0,0,0,0,[],[]⟩
 else ⟨6907548378416,-11025143925624,-2326571590953,75310030336,213510923387,25206647875,479335909945,0,0,[(2,256381040033)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨12861500305403,-3691209677090,0,0,461401209636,0,0,0,0,[],[]⟩
 else ⟨7271705763771,-9233222684283,-1883978183198,36092019136,252728934588,25206647875,335692600033,0,0,[(4,261560668973)],[]⟩)
 else (if j < 352 then ⟨12306954052158,-18952423625024,0,25206647875,0,25206647875,0,0,0,[],[]⟩
 else (if j < 353 then ⟨7322119059520,-8323176397092,-1833564887448,36092019136,252728934588,25206647875,147132210950,0,0,[(4,375321812330)],[]⟩
 else ⟨12357367347907,-12356450493901,0,25206647875,0,25206647875,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨7661268508355,-6580948273443,-1494415438613,0,288820953723,25206647875,109000402720,0,0,[(4,403850114969)],[]⟩
 else ⟨12407780643657,-7913467690866,0,25206647875,0,25206647875,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5952893070247,-1444002142863,0,288820953723,25206647875,25206647875,0,0,[(4,391246791031)],[]⟩
 else (if j < 392 then ⟨0,-5103397400362,0,25206647875,0,25206647875,0,0,0,[],[]⟩
 else ⟨6345888023141,0,-5032678582064,177025884589,0,0,1742088241369,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨2236121570022,0,0,25206647875,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨6396301318891,-15121142709041,-4455036674618,177025884589,0,0,1066784019912,0,0,[],[]⟩
 else ⟨2603356420298,-5061119501325,0,25206647875,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5552354061567,-18706876899495,-5666115873317,288820953723,0,0,288820953723,0,0,[],[]⟩
 else (if j < 404 then ⟨2737835212713,-4131994506397,0,25206647875,0,0,0,0,0,[],[]⟩
 else ⟨6093821544393,-13262892719186,-3343730133482,177025884589,46171234017,25206647875,170247787079,0,0,[(2,118573166645)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨12861500305403,-15922180676522,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨7560441916856,-8439198263298,-1595242030112,0,252728934588,25206647875,222109709494,0,0,[(3,372808904722)],[]⟩)
 else (if j < 412 then ⟨12407780643657,-10370008169774,0,0,25206647875,25206647875,0,0,0,[],[]⟩
 else (if j < 413 then ⟨7610855212606,-7745704090921,-1544828734363,0,288820953723,25206647875,105237738065,0,0,[(3,406473172804)],[]⟩
 else ⟨12458193939406,-6925712755925,0,0,25206647875,25206647875,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨7661268508355,-6580948273443,-1494415438613,0,288820953723,25206647875,126163428545,0,0,[(3,420449563565)],[]⟩
 else ⟨12508607235156,-4228350043059,0,0,25206647875,25206647875,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5902479774497,-1444002142863,0,288820953723,25197794390,76080324844,0,0,[(3,403633327002)],[]⟩
 else (if j < 452 then ⟨0,-2426163743742,0,0,25206647875,25206647875,0,0,0,[],[]⟩
 else ⟨6345888023141,-16439083261563,-5032678582064,177025884589,0,0,1858003480227,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨5027933705345,-5990244496252,0,25206647875,0,0,0,0,0,[],[]⟩
 else ⟨5501940765818,-18142560945133,-7513464561643,288820953723,0,0,288820953723,0,0,[],[]⟩)
 else (if j < 460 then ⟨5608949745686,-5061119501325,0,25206647875,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨7598144999250,-11025584156437,-2057906722223,33097086513,97711366241,0,288820953723,0,0,[],[]⟩
 else ⟨12811087009653,-14269901145174,0,0,25206647875,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨7510028621107,-9509460603939,-1645655325862,0,252728934588,25206647875,391386592474,0,0,[(2,295599051234)],[]⟩
 else ⟨12861500305403,-9013732042515,0,0,25206647875,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨7560441916856,-8619658358976,-1595242030112,0,288820953723,25206647875,224560569992,0,0,[(2,411719288475)],[]⟩
 else (if j < 472 then ⟨12911913601152,-5847865262620,0,0,25206647875,0,0,0,0,[],[]⟩
 else ⟨7610855212606,-7745704090921,-1544828734363,0,288820953723,25206647875,25206647875,0,0,[(2,432683874617)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨12357367347907,-4500153512266,0,25206647875,0,25206647875,0,0,0,[],[]⟩
 else ⟨7661268508355,-6760121681944,-1494415438613,0,288820953723,25206647875,72700618865,0,0,[(2,453648460759)],[]⟩)
 else (if j < 480 then ⟨12508607235156,-2442640914121,0,0,25206647875,25206647875,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6132066478748,-1444002142863,0,288820953723,25206647875,25206647875,0,0,[(2,428441812884)],[]⟩
 else ⟨0,-1158941543336,0,0,25206647875,25206647875,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-12528798608297,-2908367966995,0,0,0,288820953723,0,0,[],[]⟩
 else ⟨6654407153656,-7491594224821,0,93449817355,0,25206647875,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-11549194632649,-2330726059548,0,0,0,288820953723,0,0,[],[]⟩
 else (if j < 520 then ⟨8248702995907,-4506573248080,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-10569590657000,-1753084152102,0,0,0,288820953723,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨12811087009653,-8594192196689,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-9589986681352,-1645655325862,0,0,0,288820953723,0,0,[],[]⟩)
 else (if j < 528 then ⟨12357367347907,-5721059977458,0,0,0,25206647875,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-8610382705703,-1595242030112,0,0,0,288820953723,0,0,[],[]⟩
 else ⟨12407780643657,-3812305164637,0,0,0,25206647875,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-7630778730055,-1544828734363,0,0,0,288820953723,0,0,[],[]⟩
 else ⟨12458193939406,-2440219356694,0,0,0,25206647875,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6737641907446,-1494415438613,0,0,0,288820953723,0,0,[],[]⟩
 else (if j < 540 then ⟨8050803476639,-628055203196,0,0,0,25206647875,0,0,0,[],[]⟩
 else ⟨0,-6160000000000,-1444002142863,0,0,0,288820953723,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-234940526714,0,0,0,25206647875,0,0,0,[],[]⟩
 else ⟨10049047965201,-5587135185171,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-11887531209522,-2330726059548,0,0,0,288820953723,0,0,[],[]⟩
 else (if j < 580 then ⟨8077777473871,-18931723974721,0,596841365217,0,0,0,0,0,[],[]⟩
 else ⟨0,-10907927233874,-1805109760611,0,0,0,288820953723,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨11534352001692,-7733636302856,0,171071211208,0,0,0,0,0,[],[]⟩
 else ⟨0,-9928323258225,-1645655325862,0,0,0,288820953723,0,0,[],[]⟩)
 else (if j < 588 then ⟨11582427263423,-2648323258225,0,0,0,25206647875,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-8948719282577,-1595242030112,0,0,0,288820953723,0,0,[],[]⟩
 else ⟨12481560582186,-1953702160437,0,0,0,21517650948,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7969115306928,-1544828734363,0,0,0,288820953723,0,0,[],[]⟩
 else ⟨12458193939406,-1256110406392,0,0,177868469285,25206647875,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6989511331280,-1494415438613,0,0,0,288820953723,0,0,[],[]⟩
 else (if j < 600 then ⟨12508607235156,-628055203196,0,0,288820953723,25206647875,0,0,0,[],[]⟩
 else ⟨0,-6440000000000,-1444002142863,0,0,0,288820953723,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,288820953723,25206647875,0,0,0,[],[]⟩
 else ⟨12307709867642,-6623493897371,0,110131822961,0,0,0,0,0,[],[⟨1,2,122,160922940014⟩]⟩)
 else (if j < 641 then ⟨0,-11246263810747,-1877293798882,0,0,0,288820953723,0,0,[],[]⟩
 else (if j < 644 then ⟨13327012694277,-5263983969880,0,94038629840,0,0,0,0,0,[],[⟨1,2,122,196066673607⟩]⟩
 else ⟨0,-10266659835099,-1645655325862,0,0,0,288820953723,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨13968058393507,-2203686816398,0,0,0,0,0,0,0,[],[⟨1,2,122,224204216289⟩]⟩
 else ⟨0,-9287055859450,-1595242030112,0,0,0,288820953723,0,0,[],[]⟩)
 else (if j < 652 then ⟨14087621194486,-1399676962666,0,0,37328228222,0,0,0,0,[],[⟨1,2,122,195951265556⟩]⟩
 else (if j < 653 then ⟨0,-8307451883802,-1544828734363,0,0,0,288820953723,0,0,[],[]⟩
 else ⟨13752046694882,-429230759333,0,0,0,0,0,0,0,[],[⟨1,2,122,214615379667⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-7327847908153,-1494415438613,0,0,0,288820953723,0,0,[],[]⟩
 else ⟨11770425875143,-591912923171,0,0,0,0,0,0,0,[],[⟨2,1,286,192402996709⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,-1444002142863,0,0,0,288820953723,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-130161132927,0,0,0,13586590498,0,0,0,[],[⟨2,1,286,166861979198⟩]⟩
 else ⟨14164973176781,-3889710732365,0,0,0,0,0,0,0,[],[⟨1,2,156,338471541782⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨14384407967913,-3268687854211,0,0,0,0,0,0,0,[],[⟨1,2,156,359749441998⟩,⟨1,1,162,41954947260⟩]⟩
 else ⟨13770375119819,-2575384556000,0,0,0,0,0,0,0,[],[⟨1,1,162,429230759333⟩]⟩)
 else (if j < 717 then ⟨13596824700563,-2230958985530,0,18046009568,0,0,0,0,0,[],[⟨1,1,162,436977134027⟩]⟩
 else (if j < 721 then ⟨11652696232278,-2622807457099,0,76710692975,467586105821,0,0,0,0,[],[]⟩
 else ⟨0,-1068176721485,0,0,464562497464,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-4642936964494,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨13242227221030,-4820077252842,0,0,0,0,0,0,0,[],[⟨1,2,186,592067847071⟩]⟩
 else ⟨13179741838415,-4372268354543,0,14112334796,0,0,0,0,0,[],[⟨1,2,186,592067847071⟩]⟩))
 else (if j < 777 then ⟨13097149840137,-4061089829554,0,30737996549,0,0,0,0,0,[],[⟨1,2,186,592067847071⟩]⟩
 else (if j < 781 then ⟨12751607359205,-4170005716929,0,88706818430,0,0,0,0,0,[],[⟨1,2,186,558170447890⟩]⟩
 else ⟨0,-4315121836230,0,169168288437,0,0,0,0,0,[],[⟨1,2,186,489801987824⟩]⟩))))))))

def p38_e34T28W1282 : Book := ⟨38,true,false,86972906413044,-135735341414261,6519573144214,439479642422,8942268003169,625943551089091,25206647875,25206647875,⟨53,16,10,1,0,0,0,5⟩,p38_e34T28W1282Rates⟩
def p38_e34T28W1282Root : AcrossRates := ⟨0,0,-374498234884,1668330204577,-1561727619872,1561727619872,1,50⟩
def p38_e34T28W1282Exterior : FrontRates := ⟨20000000000,1561727619872,0,0⟩

theorem p38_e34T28W1282_upper : weightedUpper p38_e34T28W1282 = -6212293745876 := by decide +kernel

theorem p38_e34T28W1282_private : PrivOK p38_e34T28W1282 := by
  have a : groups.all (fun p => (p38_e34T28W1282.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p38_e34T28W1282Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p38_e34T28W1282Test0 : p38_e34T28W1282Keys0.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p38_e34T28W1282Test2 : p38_e34T28W1282Keys2.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p38_e34T28W1282Test4 : p38_e34T28W1282Keys4.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p38_e34T28W1282Test6 : p38_e34T28W1282Keys6.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p38_e34T28W1282Test8 : p38_e34T28W1282Keys8.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p38_e34T28W1282Test10 : p38_e34T28W1282Keys10.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p38_e34T28W1282Test12 : p38_e34T28W1282Keys12.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p38_e34T28W1282Test14 : p38_e34T28W1282Keys14.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p38_e34T28W1282Test16 : p38_e34T28W1282Keys16.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p38_e34T28W1282Test18 : p38_e34T28W1282Keys18.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p38_e34T28W1282Test20 : p38_e34T28W1282Keys20.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p38_e34T28W1282Test22 : p38_e34T28W1282Keys22.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p38_e34T28W1282Test24 : p38_e34T28W1282Keys24.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p38_e34T28W1282Test26 : p38_e34T28W1282Keys26.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p38_e34T28W1282Test28 : p38_e34T28W1282Keys28.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p38_e34T28W1282Test30 : p38_e34T28W1282Keys30.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p38_e34T28W1282Test32 : p38_e34T28W1282Keys32.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p38_e34T28W1282Test34 : p38_e34T28W1282Keys34.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p38_e34T28W1282Test36 : p38_e34T28W1282Keys36.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p38_e34T28W1282Test38 : p38_e34T28W1282Keys38.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p38_e34T28W1282Test40 : p38_e34T28W1282Keys40.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p38_e34T28W1282Test42 : p38_e34T28W1282Keys42.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p38_e34T28W1282Test44 : p38_e34T28W1282Keys44.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p38_e34T28W1282Test46 : p38_e34T28W1282Keys46.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p38_e34T28W1282Test48 : p38_e34T28W1282Keys48.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p38_e34T28W1282Test50 : p38_e34T28W1282Keys50.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p38_e34T28W1282Test52 : p38_e34T28W1282Keys52.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p38_e34T28W1282Test54 : p38_e34T28W1282Keys54.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p38_e34T28W1282Test56 : p38_e34T28W1282Keys56.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p38_e34T28W1282Test58 : p38_e34T28W1282Keys58.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p38_e34T28W1282Test60 : p38_e34T28W1282Keys60.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p38_e34T28W1282Test62 : p38_e34T28W1282Keys62.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p38_e34T28W1282Test64 : p38_e34T28W1282Keys64.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p38_e34T28W1282Test66 : p38_e34T28W1282Keys66.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p38_e34T28W1282Test68 : p38_e34T28W1282Keys68.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p38_e34T28W1282Test70 : p38_e34T28W1282Keys70.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p38_e34T28W1282Test72 : p38_e34T28W1282Keys72.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p38_e34T28W1282Test74 : p38_e34T28W1282Keys74.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p38_e34T28W1282Test76 : p38_e34T28W1282Keys76.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p38_e34T28W1282Test78 : p38_e34T28W1282Keys78.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p38_e34T28W1282Test80 : p38_e34T28W1282Keys80.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p38_e34T28W1282Test82 : p38_e34T28W1282Keys82.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p38_e34T28W1282Test84 : p38_e34T28W1282Keys84.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p38_e34T28W1282Test86 : p38_e34T28W1282Keys86.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p38_e34T28W1282Test88 : p38_e34T28W1282Keys88.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p38_e34T28W1282Test90 : p38_e34T28W1282Keys90.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p38_e34T28W1282Test92 : p38_e34T28W1282Keys92.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p38_e34T28W1282Test94 : p38_e34T28W1282Keys94.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p38_e34T28W1282Test96 : p38_e34T28W1282Keys96.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p38_e34T28W1282Test98 : p38_e34T28W1282Keys98.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p38_e34T28W1282Test100 : p38_e34T28W1282Keys100.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p38_e34T28W1282Test102 : p38_e34T28W1282Keys102.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p38_e34T28W1282Test104 : p38_e34T28W1282Keys104.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p38_e34T28W1282Test106 : p38_e34T28W1282Keys106.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p38_e34T28W1282Test108 : p38_e34T28W1282Keys108.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p38_e34T28W1282Test110 : p38_e34T28W1282Keys110.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p38_e34T28W1282Test112 : p38_e34T28W1282Keys112.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p38_e34T28W1282Test114 : p38_e34T28W1282Keys114.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p38_e34T28W1282Test116 : p38_e34T28W1282Keys116.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p38_e34T28W1282Test118 : p38_e34T28W1282Keys118.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p38_e34T28W1282Test120 : p38_e34T28W1282Keys120.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p38_e34T28W1282Test122 : p38_e34T28W1282Keys122.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p38_e34T28W1282Test124 : p38_e34T28W1282Keys124.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p38_e34T28W1282Test126 : p38_e34T28W1282Keys126.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p38_e34T28W1282Test128 : p38_e34T28W1282Keys128.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p38_e34T28W1282Test130 : p38_e34T28W1282Keys130.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p38_e34T28W1282Test132 : p38_e34T28W1282Keys132.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p38_e34T28W1282Test134 : p38_e34T28W1282Keys134.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p38_e34T28W1282Test136 : p38_e34T28W1282Keys136.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p38_e34T28W1282Test138 : p38_e34T28W1282Keys138.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p38_e34T28W1282Test140 : p38_e34T28W1282Keys140.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p38_e34T28W1282Test142 : p38_e34T28W1282Keys142.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p38_e34T28W1282Test144 : p38_e34T28W1282Keys144.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p38_e34T28W1282Test146 : p38_e34T28W1282Keys146.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p38_e34T28W1282Test148 : p38_e34T28W1282Keys148.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p38_e34T28W1282Test150 : p38_e34T28W1282Keys150.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p38_e34T28W1282Test152 : p38_e34T28W1282Keys152.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p38_e34T28W1282Test154 : p38_e34T28W1282Keys154.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p38_e34T28W1282Test156 : p38_e34T28W1282Keys156.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p38_e34T28W1282Test158 : p38_e34T28W1282Keys158.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T28W1282Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p38_e34T28W1282Test160 : p38_e34T28W1282Keys160.all (width38Test p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0) = true := by decide +kernel

theorem p38_e34T28W1282_checked : Width38Checked p38_e34T28W1282 p38_e34T28W1282Root p38_e34T28W1282Exterior 1282 0 := by
  apply width38_of_test
  rw [show groups = p38_e34T28W1282Keys0 ++ p38_e34T28W1282Keys2 ++ p38_e34T28W1282Keys4 ++ p38_e34T28W1282Keys6 ++ p38_e34T28W1282Keys8 ++ p38_e34T28W1282Keys10 ++ p38_e34T28W1282Keys12 ++ p38_e34T28W1282Keys14 ++ p38_e34T28W1282Keys16 ++ p38_e34T28W1282Keys18 ++ p38_e34T28W1282Keys20 ++ p38_e34T28W1282Keys22 ++ p38_e34T28W1282Keys24 ++ p38_e34T28W1282Keys26 ++ p38_e34T28W1282Keys28 ++ p38_e34T28W1282Keys30 ++ p38_e34T28W1282Keys32 ++ p38_e34T28W1282Keys34 ++ p38_e34T28W1282Keys36 ++ p38_e34T28W1282Keys38 ++ p38_e34T28W1282Keys40 ++ p38_e34T28W1282Keys42 ++ p38_e34T28W1282Keys44 ++ p38_e34T28W1282Keys46 ++ p38_e34T28W1282Keys48 ++ p38_e34T28W1282Keys50 ++ p38_e34T28W1282Keys52 ++ p38_e34T28W1282Keys54 ++ p38_e34T28W1282Keys56 ++ p38_e34T28W1282Keys58 ++ p38_e34T28W1282Keys60 ++ p38_e34T28W1282Keys62 ++ p38_e34T28W1282Keys64 ++ p38_e34T28W1282Keys66 ++ p38_e34T28W1282Keys68 ++ p38_e34T28W1282Keys70 ++ p38_e34T28W1282Keys72 ++ p38_e34T28W1282Keys74 ++ p38_e34T28W1282Keys76 ++ p38_e34T28W1282Keys78 ++ p38_e34T28W1282Keys80 ++ p38_e34T28W1282Keys82 ++ p38_e34T28W1282Keys84 ++ p38_e34T28W1282Keys86 ++ p38_e34T28W1282Keys88 ++ p38_e34T28W1282Keys90 ++ p38_e34T28W1282Keys92 ++ p38_e34T28W1282Keys94 ++ p38_e34T28W1282Keys96 ++ p38_e34T28W1282Keys98 ++ p38_e34T28W1282Keys100 ++ p38_e34T28W1282Keys102 ++ p38_e34T28W1282Keys104 ++ p38_e34T28W1282Keys106 ++ p38_e34T28W1282Keys108 ++ p38_e34T28W1282Keys110 ++ p38_e34T28W1282Keys112 ++ p38_e34T28W1282Keys114 ++ p38_e34T28W1282Keys116 ++ p38_e34T28W1282Keys118 ++ p38_e34T28W1282Keys120 ++ p38_e34T28W1282Keys122 ++ p38_e34T28W1282Keys124 ++ p38_e34T28W1282Keys126 ++ p38_e34T28W1282Keys128 ++ p38_e34T28W1282Keys130 ++ p38_e34T28W1282Keys132 ++ p38_e34T28W1282Keys134 ++ p38_e34T28W1282Keys136 ++ p38_e34T28W1282Keys138 ++ p38_e34T28W1282Keys140 ++ p38_e34T28W1282Keys142 ++ p38_e34T28W1282Keys144 ++ p38_e34T28W1282Keys146 ++ p38_e34T28W1282Keys148 ++ p38_e34T28W1282Keys150 ++ p38_e34T28W1282Keys152 ++ p38_e34T28W1282Keys154 ++ p38_e34T28W1282Keys156 ++ p38_e34T28W1282Keys158 ++ p38_e34T28W1282Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p38_e34T28W1282Test0, p38_e34T28W1282Test2, p38_e34T28W1282Test4, p38_e34T28W1282Test6, p38_e34T28W1282Test8, p38_e34T28W1282Test10, p38_e34T28W1282Test12, p38_e34T28W1282Test14, p38_e34T28W1282Test16, p38_e34T28W1282Test18, p38_e34T28W1282Test20, p38_e34T28W1282Test22, p38_e34T28W1282Test24, p38_e34T28W1282Test26, p38_e34T28W1282Test28, p38_e34T28W1282Test30, p38_e34T28W1282Test32, p38_e34T28W1282Test34, p38_e34T28W1282Test36, p38_e34T28W1282Test38, p38_e34T28W1282Test40, p38_e34T28W1282Test42, p38_e34T28W1282Test44, p38_e34T28W1282Test46, p38_e34T28W1282Test48, p38_e34T28W1282Test50, p38_e34T28W1282Test52, p38_e34T28W1282Test54, p38_e34T28W1282Test56, p38_e34T28W1282Test58, p38_e34T28W1282Test60, p38_e34T28W1282Test62, p38_e34T28W1282Test64, p38_e34T28W1282Test66, p38_e34T28W1282Test68, p38_e34T28W1282Test70, p38_e34T28W1282Test72, p38_e34T28W1282Test74, p38_e34T28W1282Test76, p38_e34T28W1282Test78, p38_e34T28W1282Test80, p38_e34T28W1282Test82, p38_e34T28W1282Test84, p38_e34T28W1282Test86, p38_e34T28W1282Test88, p38_e34T28W1282Test90, p38_e34T28W1282Test92, p38_e34T28W1282Test94, p38_e34T28W1282Test96, p38_e34T28W1282Test98, p38_e34T28W1282Test100, p38_e34T28W1282Test102, p38_e34T28W1282Test104, p38_e34T28W1282Test106, p38_e34T28W1282Test108, p38_e34T28W1282Test110, p38_e34T28W1282Test112, p38_e34T28W1282Test114, p38_e34T28W1282Test116, p38_e34T28W1282Test118, p38_e34T28W1282Test120, p38_e34T28W1282Test122, p38_e34T28W1282Test124, p38_e34T28W1282Test126, p38_e34T28W1282Test128, p38_e34T28W1282Test130, p38_e34T28W1282Test132, p38_e34T28W1282Test134, p38_e34T28W1282Test136, p38_e34T28W1282Test138, p38_e34T28W1282Test140, p38_e34T28W1282Test142, p38_e34T28W1282Test144, p38_e34T28W1282Test146, p38_e34T28W1282Test148, p38_e34T28W1282Test150, p38_e34T28W1282Test152, p38_e34T28W1282Test154, p38_e34T28W1282Test156, p38_e34T28W1282Test158, p38_e34T28W1282Test160]

end Erdos151.Order67.Master
