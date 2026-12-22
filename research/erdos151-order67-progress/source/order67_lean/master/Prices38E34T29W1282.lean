import order67_lean.master.Width38

/-! Integer prices for H = 38 at 34 ≤ E ≤ 50. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000

def p38_e34T29W1282Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,75236978748,0,288189890114,0,0,[],[]⟩
 else ⟨0,0,0,0,75236978748,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,75236978748,0,79978354179,505603607368,0,[(10,208211535936)],[]⟩
 else (if j < 57 then ⟨0,0,-502219199325,0,75236978748,0,288189890114,0,0,[],[]⟩
 else ⟨0,0,0,0,75236978748,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-150473957497,0,75236978748,0,164212643125,0,0,[(9,127845103251)],[]⟩
 else ⟨0,-249137497993,0,0,75236978748,0,288189890114,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,0,0,0,75236978748,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-249137497993,0,0,75236978748,0,75236978748,344763021252,0,[(9,212952911366)],[]⟩
 else ⟨-150473957497,0,-1078598979554,0,75236978748,0,288189890114,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-150473957497,0,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨-150473957497,0,-300947914994,0,75236978748,0,253642332840,0,0,[(10,72470010652)],[]⟩)
 else (if j < 117 then ⟨0,-1509866842403,-506917770274,0,75236978748,0,288189890114,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-1509866842403,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨0,-1509866842403,-150473957497,0,75236978748,0,149899570346,0,0,[(8,143238419788)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-98663540496,0,0,75236978748,0,288189890114,0,0,[],[]⟩
 else ⟨0,0,0,0,75236978748,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-98663540496,0,0,75236978748,0,75236978748,136508680834,0,[(8,212952911366)],[]⟩
 else (if j < 169 then ⟨-300947914994,0,-1654978759782,0,75236978748,0,288189890114,0,0,[],[]⟩
 else ⟨-300947914994,0,0,0,75236978748,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-300947914994,0,-451421872491,0,75236978748,0,374525034880,0,0,[(8,37349285474)],[]⟩
 else ⟨-150473957497,-3071544101807,-1083297550502,0,75236978748,0,288189890114,0,0,[],[]⟩)
 else (if j < 174 then ⟨-150473957497,-3071544101807,0,0,75236978748,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-150473957497,-3071544101807,-300947914994,0,75236978748,0,227055572772,0,0,[(7,102857362225)],[]⟩
 else ⟨0,-1509866842403,-511616341222,0,75236978748,0,288189890114,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-1509866842403,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨0,-1509866842403,-150473957497,0,75236978748,0,127292887395,0,0,[(7,145967234391),(8,14929768328)],[]⟩)
 else (if j < 181 then ⟨0,0,0,0,75236978748,0,288189890114,0,0,[],[]⟩
 else (if j < 182 then ⟨0,0,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨0,51810417001,0,0,75236978748,0,75236978748,0,0,[(7,220763178169)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-451421872491,0,-2231358540010,0,75236978748,0,288189890114,0,0,[],[]⟩
 else ⟨-451421872491,0,0,0,75236978748,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-451421872491,0,-601895829988,0,75236978748,0,592871818557,127111538937,0,[],[]⟩
 else (if j < 229 then ⟨-300947914994,-3961867135297,-1659677330730,0,75236978748,0,288189890114,0,0,[],[]⟩
 else ⟨-300947914994,-3961867135297,0,0,75236978748,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-300947914994,-3961867135297,-451421872491,0,75236978748,0,383305789841,0,0,[(8,36761964106)],[]⟩
 else ⟨-150473957497,-3071544101807,-1087996121450,0,75236978748,0,288189890114,0,0,[],[]⟩)
 else (if j < 234 then ⟨-150473957497,-3071544101807,0,0,75236978748,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-150473957497,-3071544101807,-300947914994,0,75236978748,0,205389456876,0,0,[(6,119217160771)],[]⟩
 else ⟨0,-1509866842403,-533388704132,0,75236978748,0,288189890114,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1509866842403,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨0,-1509866842403,-150473957497,0,75236978748,0,107785870042,0,0,[(6,173001559269),(11,7402460803)],[]⟩)
 else (if j < 241 then ⟨0,0,0,0,75236978748,0,288189890114,0,0,[],[]⟩
 else (if j < 242 then ⟨0,0,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨0,51810417001,0,0,75236978748,0,75236978748,0,0,[(6,253928314045)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-601895829988,0,-2807738320238,0,75236978748,0,288189890114,0,0,[],[]⟩
 else ⟨-601895829988,0,0,0,75236978748,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-451421872491,-5309062367823,-2236057110958,0,75236978748,0,288189890114,0,0,[],[]⟩
 else (if j < 288 then ⟨-451421872491,-5309062367823,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨-300947914994,-4529600527209,-1664375901679,0,75236978748,0,288189890114,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-300947914994,-4529600527209,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨-150473957497,-3071544101807,-1109768484360,0,75236978748,0,288189890114,0,0,[],[]⟩)
 else (if j < 294 then ⟨-150473957497,-3071544101807,0,0,75236978748,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-150473957497,-3071544101807,-300947914994,0,75236978748,0,156591807461,622450224810,0,[(10,131598082653)],[]⟩
 else ⟨0,-1509866842403,-555161067042,0,75236978748,0,288189890114,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-1509866842403,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨0,-1509866842403,-150473957497,0,75236978748,0,75236978748,1031865052117,0,[(10,212952911366)],[]⟩)
 else (if j < 301 then ⟨0,0,-553649724,0,75236978748,0,288189890114,0,0,[],[]⟩
 else (if j < 302 then ⟨0,0,0,0,75236978748,0,0,0,0,[],[]⟩
 else ⟨0,0,0,0,75236978748,0,75236978748,627731592296,0,[(10,212952911366)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-7973619109343,0,-7049385346250,272656165232,0,0,744156794029,0,0,[],[]⟩
 else ⟨-14119328799374,0,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-6706427989203,-11827987643897,-2499620798601,57850726037,203919257740,37607896932,668901214083,0,0,[],[]⟩
 else (if j < 344 then ⟨-15469568247257,-11267987643897,0,337850726037,0,75236978748,0,0,0,[],[]⟩
 else ⟨-6695213532467,-9960003200679,-847113074514,0,262944626514,75236978748,610274072953,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-2464351030460,-32717206015286,0,101142187249,0,75236978748,0,0,0,[],[]⟩
 else ⟨-6608927897270,-9277755551305,-399109938887,8023540288,256095728964,75236978748,504244290758,0,0,[],[]⟩)
 else (if j < 352 then ⟨-352758331995,-18521692322170,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-6413059901267,-8348947590115,-74160580903,2349285474,285840604640,75236978748,437774351846,0,0,[],[]⟩
 else ⟨-1707023949468,-13012672705954,0,0,0,75236978748,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨-6262585943770,-7522276215565,76313376594,2349285474,278991707089,75236978748,259106966002,0,0,[(3,251475508963)],[]⟩
 else ⟨-1556549991971,-8240985940239,0,0,0,75236978748,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-6695604841015,226787334091,2349285474,285840604640,75236978748,75236978748,0,0,[(3,367482077406)],[]⟩
 else (if j < 392 then ⟨0,-4709703443929,0,0,0,75236978748,0,0,0,[],[]⟩
 else ⟨-8248362865895,0,-7874304724588,288189890114,0,0,1269163393990,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-11268968534403,0,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-7886529657703,-17832417087910,-6896978805880,261769983777,0,0,423700332499,0,0,[],[]⟩
 else ⟨-2765298945454,-64596553032843,0,101142187249,0,75236978748,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-5689931101774,-10744279979251,-1820511313309,6004408973,256940217541,0,604627249434,0,0,[],[]⟩
 else (if j < 404 then ⟨-2614824987957,-29795481368097,0,101142187249,0,75236978748,0,0,0,[],[]⟩
 else ⟨-6726630846824,-9880218200484,-909947703227,3927164295,260192104957,75236978748,504140393817,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨-658663540496,-16954507834040,0,25905208501,0,0,0,0,0,[],[]⟩
 else ⟨-6563533858764,-9025145007168,-308321861873,2349285474,285840604640,75236978748,495065040345,0,0,[],[]⟩)
 else (if j < 412 then ⟨-352758331995,-10651919241628,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 413 then ⟨-6413059901267,-8198473632618,-74160580903,2349285474,278991707089,75236978748,305222177962,0,0,[(2,139503613583),(4,15802818023)],[]⟩
 else ⟨-1707023949468,-7934658164763,0,0,0,75236978748,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨-6253188801873,-7350658688800,76313376594,1174642737,287015247377,75236978748,153324880434,0,0,[(2,368214039292)],[]⟩
 else ⟨-1556549991971,-4901254950199,0,0,0,75236978748,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-6502843744982,226787334091,0,288189890114,75236978748,120669814309,0,0,[(2,500420246495)],[]⟩
 else (if j < 452 then ⟨0,-2674402951939,0,0,0,75236978748,0,0,0,[],[]⟩
 else ⟨-8037003615200,-18942784346161,-7473358586108,261769983777,0,0,837860535440,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-31202940196663,-96280594090551,0,3787512056460,0,0,0,0,0,[],[]⟩
 else ⟨-5792369787485,-11710541422143,-2300820549964,0,262944626514,0,788983251099,0,0,[],[]⟩)
 else (if j < 460 then ⟨-959611455490,-26196623912171,0,25905208501,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-6143513940614,-10817160960160,-1641323380616,2349285474,285840604640,30176489177,437631808680,0,0,[],[]⟩
 else ⟨-809137497993,-15287007374245,0,25905208501,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-6695213532467,-9921192807228,-851811645462,0,288189890114,75236978748,288189890114,0,0,[],[]⟩
 else ⟨-658663540496,-9766962126534,0,25905208501,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-6544739574970,-8900561213176,-275431865234,0,288189890114,75236978748,288189890114,0,0,[],[]⟩
 else (if j < 472 then ⟨-1857497906965,-6816140806289,0,0,0,75236978748,0,0,0,[],[]⟩
 else ⟨-6394265617473,-8086077262935,-74160580903,0,288189890114,75236978748,154978583190,0,0,[(2,185204962474)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨-1707023949468,-4735981803969,0,0,0,75236978748,0,0,0,[],[]⟩
 else ⟨-6330881111616,-7489857702671,42165792671,10886181455,277303708659,75236978748,75236978748,0,0,[(2,298302489062)],[]⟩)
 else (if j < 480 then ⟨-1556549991971,-2915732814456,0,0,0,75236978748,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-6784776327855,192639750168,10886181455,277303708659,75236978748,75236978748,0,0,[(2,209582045050),(8,3370866316)],[]⟩
 else ⟨0,-1147927582947,0,0,0,75236978748,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-5942843744982,-12820908680394,-3928978836250,0,0,0,288189890114,0,0,[],[]⟩
 else ⟨-1110085412987,-23964425307485,0,25905208501,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-5792369787485,-11871145367029,-3357297626970,0,0,0,288189890114,0,0,[],[]⟩
 else (if j < 520 then ⟨-959611455490,-14079190942786,0,25905208501,0,0,0,0,0,[],[]⟩
 else ⟨-5641895829988,-10921382053664,-2785616417690,0,0,0,288189890114,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨-809137497993,-9071336781687,0,25905208501,0,0,0,0,0,[],[]⟩
 else ⟨-5491421872491,-9971618740299,-2213935208411,0,0,0,288189890114,0,0,[],[]⟩)
 else (if j < 528 then ⟨-658663540496,-6014434702030,0,25905208501,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-5340947914994,-9021855426935,-1642253999131,0,0,0,288189890114,0,0,[],[]⟩
 else ⟨-1857497906965,-4173884005241,0,0,0,75236978748,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-5190473957497,-8073205984223,-1070572789851,0,0,0,288189890114,0,0,[],[]⟩
 else ⟨-1707023949468,-2851212974831,0,0,0,75236978748,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-5040000000000,-7245850755271,-498891580571,0,0,0,288189890114,0,0,[],[]⟩
 else (if j < 540 then ⟨-1556549991971,-1426591212649,0,0,0,75236978748,0,0,0,[],[]⟩
 else ⟨0,-6418495526318,0,0,0,0,288189890114,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-147335629286,0,0,0,75236978748,0,0,0,[],[]⟩
 else ⟨-38078715045200,-117229126525934,0,4646983912527,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-5792369787485,-12031749311915,-3361996197919,0,0,0,288189890114,0,0,[],[]⟩
 else (if j < 580 then ⟨-5299152516953,-18392097500320,0,568347841184,0,0,0,0,0,[],[]⟩
 else ⟨-5641895829988,-11081985998550,-2790314988639,0,0,0,288189890114,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨-1819697242402,-7455390235793,0,152225176552,0,0,0,0,0,[],[]⟩
 else ⟨-5491421872491,-10132222685185,-2218633779359,0,0,0,288189890114,0,0,[],[]⟩)
 else (if j < 588 then ⟨-2007971864462,-3375261554013,0,0,0,75236978748,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-5340947914994,-9182459371821,-1646952570079,0,0,0,288189890114,0,0,[],[]⟩
 else ⟨-1857497906965,-2480014123650,0,0,338098708527,75236978748,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-5190473957497,-8232696058456,-1075271360799,0,0,0,288189890114,0,0,[],[]⟩
 else ⟨-1707023949468,-1653342749100,0,0,215481396123,75236978748,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-5040000000000,-7282932745091,-503590151520,0,0,0,288189890114,0,0,[],[]⟩
 else (if j < 600 then ⟨-1556549991971,-826671374550,0,0,278576055813,75236978748,0,0,0,[],[]⟩
 else ⟨0,-6440000000000,0,0,0,0,288189890114,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,338098708527,75236978748,0,0,0,[],[]⟩
 else ⟨-832088349767,-12118838105787,0,283866695956,0,0,0,0,0,[],[⟨1,2,122,340674081482⟩,⟨1,1,136,49056838826⟩]⟩)
 else (if j < 641 then ⟨-5641895829988,-11242589943436,-2795013559587,0,0,0,288189890114,0,0,[],[]⟩
 else (if j < 644 then ⟨1197701278156,-4731881070802,0,25905208501,0,0,0,0,0,[],[⟨1,2,122,334473129358⟩]⟩
 else ⟨-5491421872491,-10292826630072,-2223332350307,0,0,0,288189890114,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨1214330903513,-2607886226495,0,0,0,0,0,0,0,[],[⟨1,2,122,286260532168⟩]⟩
 else ⟨-5340947914994,-9343063316707,-1651651141028,0,0,0,288189890114,0,0,[],[]⟩)
 else (if j < 652 then ⟨982960909632,-1335719241628,0,0,0,0,0,0,0,[],[⟨1,2,122,222619873605⟩]⟩
 else (if j < 653 then ⟨-5190473957497,-8393300003342,-1079969931748,0,0,0,288189890114,0,0,[],[]⟩
 else ⟨1120044120477,-495657120425,0,0,0,0,0,0,0,[],[⟨1,2,122,220388082496⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-5040000000000,-7443536689977,-508288722468,0,0,0,288189890114,0,0,[],[]⟩
 else ⟨855422649480,369930383534,0,0,0,14468434580,0,0,0,[],[⟨1,2,122,199433626347⟩]⟩)
 else (if j < 661 then ⟨0,-6720000000000,0,0,0,0,288189890114,0,0,[],[]⟩
 else (if j < 701 then ⟨0,361147661817,0,0,0,26054708953,0,0,0,[],[⟨2,1,286,163544850676⟩]⟩
 else ⟨689002204840,-4600887824076,0,0,83902328986,0,0,0,0,[],[⟨1,2,156,361259187759⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨839476162337,-3561292133959,0,0,0,0,0,0,0,[],[⟨1,2,156,226192709170⟩,⟨1,1,162,218968807575⟩]⟩
 else ⟨537564701494,-2670969100469,0,0,0,0,0,0,0,[],[⟨1,1,162,445161516745⟩]⟩)
 else (if j < 717 then ⟨663481017969,-2484528688244,0,4854181580,72352604086,0,0,0,0,[],[⟨1,1,162,447445240973⟩]⟩
 else (if j < 721 then ⟨-51810417001,-1394057353977,0,0,474627471571,0,0,0,0,[],[]⟩
 else ⟨0,-301504473682,0,0,413677614476,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-653706246989,-4411424943644,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨-175164339079,-4721459521024,0,26622214367,0,0,0,0,0,[],[⟨1,2,186,510315797026⟩]⟩
 else ⟨-260368202146,-4639719774275,0,43155397216,0,0,0,0,0,[],[⟨1,2,186,562021975912⟩]⟩))
 else (if j < 777 then ⟨-406192321255,-4649737220642,0,75441502948,0,0,0,0,0,[],[⟨1,2,186,581026591288⟩]⟩
 else (if j < 781 then ⟨81350347436,-3082861750950,0,46576030875,0,0,0,0,0,[],[⟨1,2,186,527954123985⟩]⟩
 else ⟨0,-2392266072249,0,80301972443,0,0,0,0,0,[],[⟨1,2,186,474881656682⟩]⟩))))))))

def p38_e34T29W1282 : Book := ⟨38,true,false,89084868871250,-132382421190443,0,1502351171084,9354977977998,443055160212751,75236978748,0,⟨110,14,10,0,0,0,0,27⟩,p38_e34T29W1282Rates⟩
def p38_e34T29W1282Root : AcrossRates := ⟨0,0,-12664206944582,0,20972196472,-20972196472,0,50⟩
def p38_e34T29W1282Exterior : FrontRates := ⟨20000000000,19027803528,0,0⟩

theorem p38_e34T29W1282_upper : weightedUpper p38_e34T29W1282 = -813162779567 := by decide +kernel

theorem p38_e34T29W1282_private : PrivOK p38_e34T29W1282 := by
  have a : groups.all (fun p => (p38_e34T29W1282.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p38_e34T29W1282Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p38_e34T29W1282Test0 : p38_e34T29W1282Keys0.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p38_e34T29W1282Test2 : p38_e34T29W1282Keys2.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p38_e34T29W1282Test4 : p38_e34T29W1282Keys4.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p38_e34T29W1282Test6 : p38_e34T29W1282Keys6.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p38_e34T29W1282Test8 : p38_e34T29W1282Keys8.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p38_e34T29W1282Test10 : p38_e34T29W1282Keys10.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p38_e34T29W1282Test12 : p38_e34T29W1282Keys12.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p38_e34T29W1282Test14 : p38_e34T29W1282Keys14.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p38_e34T29W1282Test16 : p38_e34T29W1282Keys16.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p38_e34T29W1282Test18 : p38_e34T29W1282Keys18.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p38_e34T29W1282Test20 : p38_e34T29W1282Keys20.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p38_e34T29W1282Test22 : p38_e34T29W1282Keys22.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p38_e34T29W1282Test24 : p38_e34T29W1282Keys24.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p38_e34T29W1282Test26 : p38_e34T29W1282Keys26.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p38_e34T29W1282Test28 : p38_e34T29W1282Keys28.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p38_e34T29W1282Test30 : p38_e34T29W1282Keys30.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p38_e34T29W1282Test32 : p38_e34T29W1282Keys32.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p38_e34T29W1282Test34 : p38_e34T29W1282Keys34.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p38_e34T29W1282Test36 : p38_e34T29W1282Keys36.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p38_e34T29W1282Test38 : p38_e34T29W1282Keys38.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p38_e34T29W1282Test40 : p38_e34T29W1282Keys40.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p38_e34T29W1282Test42 : p38_e34T29W1282Keys42.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p38_e34T29W1282Test44 : p38_e34T29W1282Keys44.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p38_e34T29W1282Test46 : p38_e34T29W1282Keys46.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p38_e34T29W1282Test48 : p38_e34T29W1282Keys48.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p38_e34T29W1282Test50 : p38_e34T29W1282Keys50.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p38_e34T29W1282Test52 : p38_e34T29W1282Keys52.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p38_e34T29W1282Test54 : p38_e34T29W1282Keys54.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p38_e34T29W1282Test56 : p38_e34T29W1282Keys56.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p38_e34T29W1282Test58 : p38_e34T29W1282Keys58.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p38_e34T29W1282Test60 : p38_e34T29W1282Keys60.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p38_e34T29W1282Test62 : p38_e34T29W1282Keys62.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p38_e34T29W1282Test64 : p38_e34T29W1282Keys64.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p38_e34T29W1282Test66 : p38_e34T29W1282Keys66.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p38_e34T29W1282Test68 : p38_e34T29W1282Keys68.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p38_e34T29W1282Test70 : p38_e34T29W1282Keys70.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p38_e34T29W1282Test72 : p38_e34T29W1282Keys72.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p38_e34T29W1282Test74 : p38_e34T29W1282Keys74.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p38_e34T29W1282Test76 : p38_e34T29W1282Keys76.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p38_e34T29W1282Test78 : p38_e34T29W1282Keys78.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p38_e34T29W1282Test80 : p38_e34T29W1282Keys80.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p38_e34T29W1282Test82 : p38_e34T29W1282Keys82.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p38_e34T29W1282Test84 : p38_e34T29W1282Keys84.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p38_e34T29W1282Test86 : p38_e34T29W1282Keys86.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p38_e34T29W1282Test88 : p38_e34T29W1282Keys88.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p38_e34T29W1282Test90 : p38_e34T29W1282Keys90.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p38_e34T29W1282Test92 : p38_e34T29W1282Keys92.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p38_e34T29W1282Test94 : p38_e34T29W1282Keys94.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p38_e34T29W1282Test96 : p38_e34T29W1282Keys96.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p38_e34T29W1282Test98 : p38_e34T29W1282Keys98.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p38_e34T29W1282Test100 : p38_e34T29W1282Keys100.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p38_e34T29W1282Test102 : p38_e34T29W1282Keys102.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p38_e34T29W1282Test104 : p38_e34T29W1282Keys104.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p38_e34T29W1282Test106 : p38_e34T29W1282Keys106.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p38_e34T29W1282Test108 : p38_e34T29W1282Keys108.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p38_e34T29W1282Test110 : p38_e34T29W1282Keys110.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p38_e34T29W1282Test112 : p38_e34T29W1282Keys112.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p38_e34T29W1282Test114 : p38_e34T29W1282Keys114.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p38_e34T29W1282Test116 : p38_e34T29W1282Keys116.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p38_e34T29W1282Test118 : p38_e34T29W1282Keys118.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p38_e34T29W1282Test120 : p38_e34T29W1282Keys120.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p38_e34T29W1282Test122 : p38_e34T29W1282Keys122.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p38_e34T29W1282Test124 : p38_e34T29W1282Keys124.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p38_e34T29W1282Test126 : p38_e34T29W1282Keys126.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p38_e34T29W1282Test128 : p38_e34T29W1282Keys128.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p38_e34T29W1282Test130 : p38_e34T29W1282Keys130.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p38_e34T29W1282Test132 : p38_e34T29W1282Keys132.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p38_e34T29W1282Test134 : p38_e34T29W1282Keys134.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p38_e34T29W1282Test136 : p38_e34T29W1282Keys136.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p38_e34T29W1282Test138 : p38_e34T29W1282Keys138.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p38_e34T29W1282Test140 : p38_e34T29W1282Keys140.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p38_e34T29W1282Test142 : p38_e34T29W1282Keys142.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p38_e34T29W1282Test144 : p38_e34T29W1282Keys144.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p38_e34T29W1282Test146 : p38_e34T29W1282Keys146.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p38_e34T29W1282Test148 : p38_e34T29W1282Keys148.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p38_e34T29W1282Test150 : p38_e34T29W1282Keys150.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p38_e34T29W1282Test152 : p38_e34T29W1282Keys152.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p38_e34T29W1282Test154 : p38_e34T29W1282Keys154.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p38_e34T29W1282Test156 : p38_e34T29W1282Keys156.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p38_e34T29W1282Test158 : p38_e34T29W1282Keys158.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel
private def p38_e34T29W1282Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p38_e34T29W1282Test160 : p38_e34T29W1282Keys160.all (width38Test p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0) = true := by decide +kernel

theorem p38_e34T29W1282_checked : Width38Checked p38_e34T29W1282 p38_e34T29W1282Root p38_e34T29W1282Exterior 1282 0 := by
  apply width38_of_test
  rw [show groups = p38_e34T29W1282Keys0 ++ p38_e34T29W1282Keys2 ++ p38_e34T29W1282Keys4 ++ p38_e34T29W1282Keys6 ++ p38_e34T29W1282Keys8 ++ p38_e34T29W1282Keys10 ++ p38_e34T29W1282Keys12 ++ p38_e34T29W1282Keys14 ++ p38_e34T29W1282Keys16 ++ p38_e34T29W1282Keys18 ++ p38_e34T29W1282Keys20 ++ p38_e34T29W1282Keys22 ++ p38_e34T29W1282Keys24 ++ p38_e34T29W1282Keys26 ++ p38_e34T29W1282Keys28 ++ p38_e34T29W1282Keys30 ++ p38_e34T29W1282Keys32 ++ p38_e34T29W1282Keys34 ++ p38_e34T29W1282Keys36 ++ p38_e34T29W1282Keys38 ++ p38_e34T29W1282Keys40 ++ p38_e34T29W1282Keys42 ++ p38_e34T29W1282Keys44 ++ p38_e34T29W1282Keys46 ++ p38_e34T29W1282Keys48 ++ p38_e34T29W1282Keys50 ++ p38_e34T29W1282Keys52 ++ p38_e34T29W1282Keys54 ++ p38_e34T29W1282Keys56 ++ p38_e34T29W1282Keys58 ++ p38_e34T29W1282Keys60 ++ p38_e34T29W1282Keys62 ++ p38_e34T29W1282Keys64 ++ p38_e34T29W1282Keys66 ++ p38_e34T29W1282Keys68 ++ p38_e34T29W1282Keys70 ++ p38_e34T29W1282Keys72 ++ p38_e34T29W1282Keys74 ++ p38_e34T29W1282Keys76 ++ p38_e34T29W1282Keys78 ++ p38_e34T29W1282Keys80 ++ p38_e34T29W1282Keys82 ++ p38_e34T29W1282Keys84 ++ p38_e34T29W1282Keys86 ++ p38_e34T29W1282Keys88 ++ p38_e34T29W1282Keys90 ++ p38_e34T29W1282Keys92 ++ p38_e34T29W1282Keys94 ++ p38_e34T29W1282Keys96 ++ p38_e34T29W1282Keys98 ++ p38_e34T29W1282Keys100 ++ p38_e34T29W1282Keys102 ++ p38_e34T29W1282Keys104 ++ p38_e34T29W1282Keys106 ++ p38_e34T29W1282Keys108 ++ p38_e34T29W1282Keys110 ++ p38_e34T29W1282Keys112 ++ p38_e34T29W1282Keys114 ++ p38_e34T29W1282Keys116 ++ p38_e34T29W1282Keys118 ++ p38_e34T29W1282Keys120 ++ p38_e34T29W1282Keys122 ++ p38_e34T29W1282Keys124 ++ p38_e34T29W1282Keys126 ++ p38_e34T29W1282Keys128 ++ p38_e34T29W1282Keys130 ++ p38_e34T29W1282Keys132 ++ p38_e34T29W1282Keys134 ++ p38_e34T29W1282Keys136 ++ p38_e34T29W1282Keys138 ++ p38_e34T29W1282Keys140 ++ p38_e34T29W1282Keys142 ++ p38_e34T29W1282Keys144 ++ p38_e34T29W1282Keys146 ++ p38_e34T29W1282Keys148 ++ p38_e34T29W1282Keys150 ++ p38_e34T29W1282Keys152 ++ p38_e34T29W1282Keys154 ++ p38_e34T29W1282Keys156 ++ p38_e34T29W1282Keys158 ++ p38_e34T29W1282Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p38_e34T29W1282Test0, p38_e34T29W1282Test2, p38_e34T29W1282Test4, p38_e34T29W1282Test6, p38_e34T29W1282Test8, p38_e34T29W1282Test10, p38_e34T29W1282Test12, p38_e34T29W1282Test14, p38_e34T29W1282Test16, p38_e34T29W1282Test18, p38_e34T29W1282Test20, p38_e34T29W1282Test22, p38_e34T29W1282Test24, p38_e34T29W1282Test26, p38_e34T29W1282Test28, p38_e34T29W1282Test30, p38_e34T29W1282Test32, p38_e34T29W1282Test34, p38_e34T29W1282Test36, p38_e34T29W1282Test38, p38_e34T29W1282Test40, p38_e34T29W1282Test42, p38_e34T29W1282Test44, p38_e34T29W1282Test46, p38_e34T29W1282Test48, p38_e34T29W1282Test50, p38_e34T29W1282Test52, p38_e34T29W1282Test54, p38_e34T29W1282Test56, p38_e34T29W1282Test58, p38_e34T29W1282Test60, p38_e34T29W1282Test62, p38_e34T29W1282Test64, p38_e34T29W1282Test66, p38_e34T29W1282Test68, p38_e34T29W1282Test70, p38_e34T29W1282Test72, p38_e34T29W1282Test74, p38_e34T29W1282Test76, p38_e34T29W1282Test78, p38_e34T29W1282Test80, p38_e34T29W1282Test82, p38_e34T29W1282Test84, p38_e34T29W1282Test86, p38_e34T29W1282Test88, p38_e34T29W1282Test90, p38_e34T29W1282Test92, p38_e34T29W1282Test94, p38_e34T29W1282Test96, p38_e34T29W1282Test98, p38_e34T29W1282Test100, p38_e34T29W1282Test102, p38_e34T29W1282Test104, p38_e34T29W1282Test106, p38_e34T29W1282Test108, p38_e34T29W1282Test110, p38_e34T29W1282Test112, p38_e34T29W1282Test114, p38_e34T29W1282Test116, p38_e34T29W1282Test118, p38_e34T29W1282Test120, p38_e34T29W1282Test122, p38_e34T29W1282Test124, p38_e34T29W1282Test126, p38_e34T29W1282Test128, p38_e34T29W1282Test130, p38_e34T29W1282Test132, p38_e34T29W1282Test134, p38_e34T29W1282Test136, p38_e34T29W1282Test138, p38_e34T29W1282Test140, p38_e34T29W1282Test142, p38_e34T29W1282Test144, p38_e34T29W1282Test146, p38_e34T29W1282Test148, p38_e34T29W1282Test150, p38_e34T29W1282Test152, p38_e34T29W1282Test154, p38_e34T29W1282Test156, p38_e34T29W1282Test158, p38_e34T29W1282Test160]

end Erdos151.Order67.Master
