import order67_lean.master.Frontier36

/-! Integer prices for the exposed vertices at 36 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p36_front8Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-4894434966680,0,49614729855,0,49614729855,0,0,[(10,582107498739)],[]⟩
 else ⟨0,0,0,0,49614729855,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,49614729855,0,61388424947,272577446038,0,[(10,119921746675)],[]⟩
 else (if j < 57 then ⟨0,0,-4829698736801,0,49614729855,0,49614729855,0,0,[(9,599302046030)],[]⟩
 else ⟨0,0,0,0,49614729855,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-99229459709,0,49614729855,0,107615823047,0,0,[(9,73694348575)],[]⟩
 else ⟨0,-11572720107554,-4161843637790,0,49614729855,0,49614729855,0,0,[(9,131695441768)],[]⟩)
 else (if j < 62 then ⟨0,-11374261188135,0,0,49614729855,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-11572720107554,0,0,49614729855,0,53312323779,225340609875,0,[(9,127997847843)],[]⟩
 else ⟨-99229459709,0,-4726129703386,0,49614729855,0,49614729855,0,0,[(9,547503226401)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-99229459709,0,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨-99229459709,0,-198458919419,0,49614729855,0,188684098316,0,0,[(8,49982281705)],[]⟩)
 else (if j < 117 then ⟨0,-12577863893790,-3946043698391,0,49614729855,0,49614729855,0,0,[(8,563757921982)],[]⟩
 else (if j < 118 then ⟨0,-12577863893790,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨0,-12577863893790,-99229459709,0,49614729855,0,108139163868,0,0,[(8,82906142147)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-11473490647845,0,0,49614729855,0,534296600905,0,0,[(8,115830002589)],[]⟩
 else ⟨0,-11374261188135,0,0,49614729855,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-11473490647845,0,0,49614729855,0,49614729855,126923513430,0,[(8,131695441768)],[]⟩
 else (if j < 169 then ⟨-11916218960528,0,-951393659629,0,49614729855,0,49614729855,0,0,[(6,131695441768)],[]⟩
 else ⟨-198458919419,0,0,0,49614729855,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-198458919419,0,-297688379128,0,49614729855,0,280412325015,0,0,[(8,17058421263)],[]⟩
 else ⟨-99229459709,-13781466599445,-198458919419,0,49614729855,0,622783083494,0,0,[(8,49982281705)],[]⟩)
 else (if j < 174 then ⟨-99229459709,-13781466599445,0,0,49614729855,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-99229459709,-13781466599445,-198458919419,0,49614729855,0,166667351763,0,0,[(7,57122607663)],[]⟩
 else ⟨0,-12577863893790,-99229459709,0,49614729855,0,520365604291,0,0,[(7,94749876739)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-12577863893790,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨0,-12577863893790,-99229459709,0,49614729855,0,89734820043,0,0,[(7,94749876739)],[]⟩)
 else (if j < 181 then ⟨0,-11374261188135,0,0,49614729855,0,454760566619,0,0,[(11,84240001883)],[]⟩
 else (if j < 182 then ⟨0,-11374261188135,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨0,-11374261188135,0,0,49614729855,0,49614729855,0,0,[(7,131695441768)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-297688379128,0,-523841352267,0,49614729855,0,798351104218,0,0,[],[]⟩
 else ⟨-297688379128,0,0,0,49614729855,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-297688379128,0,-396917838837,0,49614729855,0,444543913931,126923513430,0,[],[]⟩
 else (if j < 229 then ⟨-198458919419,-14436688043022,-297688379128,0,49614729855,0,634710330151,0,0,[(8,17058421263)],[]⟩
 else ⟨-198458919419,-14436688043022,0,0,49614729855,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-198458919419,-14436688043022,-297688379128,0,49614729855,0,285140121533,0,0,[(9,15163041123)],[]⟩
 else ⟨-99229459709,-13781466599445,-198458919419,0,49614729855,0,458240660253,0,0,[(5,79971650728)],[]⟩)
 else (if j < 234 then ⟨-99229459709,-13781466599445,0,0,49614729855,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-99229459709,-13781466599445,-198458919419,0,49614729855,0,148124066732,0,0,[(7,57122607663)],[]⟩
 else ⟨0,-12577863893790,-99229459709,0,49614729855,0,315583140008,0,0,[(4,165812284294)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-12577863893790,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨0,-12577863893790,-99229459709,0,49614729855,0,73770006340,0,0,[(6,110541522863)],[]⟩)
 else (if j < 241 then ⟨0,-11374261188135,0,0,49614729855,0,309701465350,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-11374261188135,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨0,-11374261188135,0,0,49614729855,0,49614729855,0,0,[(6,131695441768)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-396917838837,0,-886461695512,0,49614729855,0,790871452952,0,0,[],[]⟩
 else ⟨-396917838837,0,0,0,49614729855,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-297688379128,-15091909486598,-523841352267,0,49614729855,0,181310171622,0,0,[],[]⟩
 else (if j < 288 then ⟨-297688379128,-15091909486598,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨-198458919419,-14436688043022,-297688379128,0,49614729855,0,147193329096,0,0,[(4,34116842526)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-198458919419,-14436688043022,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨-99229459709,-13781466599445,-198458919419,0,49614729855,0,101338520894,0,0,[(5,79971650728)],[]⟩)
 else (if j < 294 then ⟨-99229459709,-13781466599445,0,0,49614729855,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-99229459709,-13781466599445,-198458919419,0,49614729855,0,109839898958,314844473002,0,[(10,71470272664)],[]⟩
 else ⟨0,-12577863893790,-99229459709,0,49614729855,0,86307546573,0,0,[(5,108717140513)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-12577863893790,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨0,-12577863893790,-99229459709,0,49614729855,0,49614729855,773368715113,0,[(10,131695441768)],[]⟩)
 else (if j < 301 then ⟨0,-11374261188135,0,0,49614729855,0,49614729855,0,0,[(5,137462630298)],[]⟩
 else (if j < 302 then ⟨0,-11374261188135,0,0,49614729855,0,0,0,0,[],[]⟩
 else ⟨0,-11374261188135,0,0,49614729855,0,58412888623,541659678508,0,[(10,122897283000)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨5764278211915,0,-1323557859548,0,49614729855,49614729855,1107389761410,0,0,[(8,8941925749)],[]⟩
 else ⟨10701213079474,0,0,0,486818638572,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5252271343514,-10442084557322,-2111874766537,76404541014,0,49614729855,854552568224,0,0,[],[]⟩
 else (if j < 344 then ⟨9962504514425,-4780249137684,0,5636059445,422774124469,49614729855,0,0,0,[],[]⟩
 else ⟨5484083392886,-9475384683228,-1484089243965,59831717306,97658798139,49614729855,856193249937,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨10084278211915,-3544726946234,0,0,373761744793,49614729855,0,0,0,[],[]⟩
 else ⟨5583312852595,-9012970021658,-1384859784256,59831717306,121478454316,49614729855,612978546073,0,0,[(2,131695441768)],[]⟩)
 else (if j < 352 then ⟨10183507671624,-2524949843351,0,0,333924543196,49614729855,0,0,0,[],[]⟩
 else (if j < 353 then ⟨5682542312305,-8271189178190,-1285630324547,59831717306,75456565019,49614729855,383852400403,0,0,[(4,131695441768)],[]⟩
 else ⟨10282737131334,-1616246303014,0,0,291839379592,49614729855,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨6260425510461,-6288066276833,-827410561002,0,105481584753,49614729855,266754003374,0,0,[],[]⟩
 else ⟨10381966591043,-860131208290,0,0,254845633874,49614729855,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-5621241156205,-728181101293,0,135506604487,49614729855,306683113510,0,0,[],[]⟩
 else (if j < 392 then ⟨0,-159787143937,0,0,224823266952,49614729855,0,0,0,[],[]⟩
 else ⟨6458884429880,0,-1813101716223,0,49614729855,0,1489078063134,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨10353476745051,0,0,0,517881997911,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨6558113889589,-9382060962665,-1450481372979,0,99610254796,0,1236420903175,0,0,[],[]⟩
 else ⟨9646364639782,-5736298965220,0,0,428410183914,49614729855,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5655614130428,-9280981883023,-1380248555736,25986692649,23628037205,49614729855,711301075310,0,0,[(5,15011872606)],[]⟩
 else (if j < 404 then ⟨9962504514425,-4394498305332,0,5636059445,383071829344,49614729855,0,0,0,[],[]⟩
 else ⟨5484083392886,-9423474672945,-1484089243965,59831717306,109488660496,49614729855,787795899776,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨10084278211915,-3188106421060,0,0,338099692276,49614729855,0,0,0,[],[]⟩
 else ⟨6061966591043,-7836769650442,-1025869480421,0,181310171622,49614729855,551044329854,0,0,[],[]⟩)
 else (if j < 412 then ⟨10183507671624,-2217370938935,0,0,303166652754,49614729855,0,0,0,[],[]⟩
 else (if j < 413 then ⟨6161196050752,-7279076364164,-926640020711,0,181310171622,49614729855,332056209903,0,0,[],[]⟩
 else ⟨10282737131334,-1376100969154,0,0,261821212859,49614729855,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨6260425510461,-6492151164600,-827410561002,0,181310171622,49614729855,221001409466,0,0,[],[]⟩
 else ⟨10381966591043,-640993276498,0,0,227453392400,49614729855,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-5705225965037,-728181101293,0,181310171622,49614729855,247485757000,0,0,[],[]⟩
 else (if j < 452 then ⟨0,0,0,0,197914328928,49614729855,0,0,0,[],[]⟩
 else ⟨6432355540897,-10235333019288,-1866159494189,3316111123,46298618732,0,1397791230418,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨10487627739513,-6692348792757,0,0,478024913768,0,0,0,0,[],[]⟩
 else ⟨6161196050752,-10621740165622,-3322162335877,49614729855,0,0,49614729855,0,0,[(5,215569057045)],[]⟩)
 else (if j < 460 then ⟨9885819292496,-5354079207700,0,0,389060996273,49614729855,0,0,0,[],[]⟩
 else (if j < 461 then ⟨5855591190296,-8870738846277,-1230265760835,989560166,180320611456,49614729855,1004872167231,0,0,[(2,162515343932)],[]⟩
 else ⟨9948040333998,-4011787200264,0,9252104552,337972631491,49614729855,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨5962737131334,-8295233477011,-1125098940130,0,181310171622,49614729855,594496373414,0,0,[],[]⟩
 else ⟨10040652304611,-2996093691158,0,10906476826,294904170269,49614729855,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨6061966591043,-7737540190733,-1025869480421,0,181310171622,49614729855,276209168977,0,0,[],[]⟩
 else (if j < 472 then ⟨10183507671624,-1928832439051,0,0,271857343320,49614729855,0,0,0,[],[]⟩
 else ⟨6161196050752,-7179846904454,-926640020711,0,181310171622,49614729855,49614729855,0,0,[(2,562549470065)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨10230440037668,-1429169134549,0,13074273416,235769049993,49614729855,0,0,0,[],[]⟩
 else ⟨6260425510461,-6392921704891,-827410561002,0,181310171622,49614729855,75175395345,0,0,[(9,113985497825)],[]⟩)
 else (if j < 480 then ⟨10352309588480,-642385719162,0,7414250641,204849873960,49614729855,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-5605996505328,-728181101293,0,181310171622,49614729855,238275208806,0,0,[(8,115830002589)],[]⟩
 else ⟨0,0,0,0,169442929166,49614729855,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-10204672038786,-1813101716223,0,0,0,181310171622,0,0,[],[]⟩
 else ⟨9786589832787,-3964672038786,0,0,0,49614729855,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-9479912335557,-1450481372979,0,0,0,181310171622,0,0,[],[]⟩
 else (if j < 520 then ⟨9885819292496,-3239912335557,0,0,0,49614729855,0,0,0,[],[]⟩
 else ⟨0,-8755152632327,-1224328399839,0,0,0,181310171622,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨9985048752206,-2637814583038,0,0,0,49614729855,0,0,0,[],[]⟩
 else ⟨0,-8030392929098,-1125098940130,0,0,0,181310171622,0,0,[],[]⟩)
 else (if j < 528 then ⟨10084278211915,-2035716830518,0,0,0,49614729855,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-7401259119131,-1025869480421,0,0,0,181310171622,0,0,[],[]⟩
 else ⟨10183507671624,-1526787622889,0,0,0,49614729855,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-6799161366611,-926640020711,0,0,0,181310171622,0,0,[],[]⟩
 else ⟨10282737131334,-1701108492684,0,0,0,49614729855,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-6115300246952,-827410561002,0,0,0,181310171622,0,0,[],[]⟩
 else (if j < 540 then ⟨10381966591043,-780338837073,0,0,0,49614729855,0,0,0,[],[]⟩
 else ⟨0,-5431439127292,-728181101293,0,0,0,181310171622,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-42133669440,0,0,0,49614729855,0,0,0,[],[]⟩
 else ⟨9786589832787,-4013597725232,0,0,0,49614729855,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-9528838022003,-1450481372979,0,0,0,181310171622,0,0,[],[]⟩
 else (if j < 580 then ⟨8899513945599,-3288838022003,0,0,0,49614729855,0,0,0,[],[]⟩
 else ⟨0,-8804078318773,-1224328399839,0,0,0,181310171622,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨10890558266732,-3554118707545,0,3616045107,343670932985,3616045107,0,0,0,[],[]⟩
 else ⟨0,-8079318615544,-1125098940130,0,0,0,181310171622,0,0,[],[]⟩)
 else (if j < 588 then ⟨10084278211915,-2545702793283,0,0,265465495096,49614729855,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-7354558912314,-1025869480421,0,0,0,181310171622,0,0,[],[]⟩
 else ⟨10183507671624,-1526787622889,0,0,66337885472,49614729855,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-6747251356329,-926640020711,0,0,0,181310171622,0,0,[],[]⟩
 else ⟨10282737131334,-1017858415259,0,0,155669242080,49614729855,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-6063390236669,-827410561002,0,0,0,181310171622,0,0,[],[]⟩
 else (if j < 600 then ⟨10381966591043,-525183900513,0,0,212977220402,49614729855,0,0,0,[],[]⟩
 else ⟨0,-5520000000000,-728181101293,0,0,0,181310171622,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,204849873960,49614729855,0,0,0,[],[]⟩
 else ⟨11216737987450,-2999139610588,0,0,0,0,0,0,0,[],[⟨1,2,122,56437349643⟩]⟩)
 else (if j < 641 then ⟨0,-8853004005219,-1224328399839,0,0,0,181310171622,0,0,[],[]⟩
 else (if j < 644 then ⟨11523066555446,-2092091376890,0,0,0,0,0,0,0,[],[⟨1,2,122,90953867691⟩]⟩
 else ⟨0,-8128244301990,-1125098940130,0,0,0,181310171622,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨11766820502479,-1345469137047,0,0,0,0,0,0,0,[],[⟨1,2,122,115041282245⟩]⟩
 else ⟨0,-7403484598760,-1025869480421,0,0,0,181310171622,0,0,[],[]⟩)
 else (if j < 652 then ⟨10707854200487,-1159329199227,0,0,0,49614729855,0,0,0,[],[⟨1,2,122,68652516409⟩,⟨2,1,286,37477143471⟩]⟩
 else (if j < 653 then ⟨0,-6695341346046,-926640020711,0,0,0,181310171622,0,0,[],[]⟩
 else ⟨10623936033947,-1101258746884,0,0,0,49614729855,0,0,0,[],[⟨2,1,286,113732967538⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-6011480226386,-827410561002,0,0,0,181310171622,0,0,[],[]⟩
 else ⟨10696292618800,-497771618671,0,0,0,49614729855,0,0,0,[],[⟨2,1,286,104775342586⟩]⟩)
 else (if j < 661 then ⟨0,-5760000000000,-728181101293,0,0,0,181310171622,0,0,[],[]⟩
 else (if j < 701 then ⟨0,0,0,0,0,49614729855,0,0,0,[],[⟨2,1,286,87061520040⟩,⟨1,1,136,30726833880⟩]⟩
 else ⟨11986680569040,-3174658147869,0,0,0,0,0,0,0,[],[⟨1,2,156,310702543453⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨12173335333165,-2620885774305,0,0,0,0,0,0,0,[],[⟨1,2,156,220770540291⟩,⟨1,1,162,106840181497⟩]⟩
 else ⟨11831023712293,-1965664330729,0,0,0,0,0,0,0,[],[⟨1,1,162,327610721788⟩]⟩)
 else (if j < 717 then ⟨10741200957903,-1115386572557,0,0,0,49614729855,0,0,0,[],[⟨1,1,162,229231913285⟩]⟩
 else (if j < 721 then ⟨11288968440743,-434016582148,0,0,0,26712946287,0,0,0,[],[⟨1,1,162,224483089174⟩]⟩
 else ⟨0,-372674179558,0,0,193330503977,25955005141,0,0,0,[],[⟨1,1,162,81763367141⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-2943252509442,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨11403738355657,-3549065639520,0,0,0,0,0,0,0,[],[⟨1,2,186,423810343977⟩]⟩
 else ⟨11318144911019,-3283287482135,0,10383191591,0,0,0,0,0,[],[⟨1,2,186,436530015429⟩]⟩))
 else (if j < 777 then ⟨11640619236479,-2527499898914,0,0,0,0,0,0,0,[],[⟨1,2,186,419007598801⟩]⟩
 else (if j < 781 then ⟨11570674839387,-2339011517742,0,21146732100,0,0,0,0,0,[],[⟨1,2,186,419007598801⟩]⟩
 else ⟨0,-1500051375386,0,24462843223,0,0,0,0,0,[],[⟨1,2,186,362379851615⟩]⟩))))))))

def p36_front8 : Book := ⟨36,true,false,82416423477019,-98865472715027,-5470048165572,0,6046705419713,90998565988366,49614729855,49614729855,⟨67,18,7,0,0,0,1,0⟩,p36_front8Rates⟩
def p36_front8Root : AcrossRates := ⟨0,0,0,1529096849004,-2334864322326,2334864322326,3,24⟩
def p36_front8Ext : FrontRates := ⟨120000000000,0,2872846894443,5745693788886⟩

theorem p36_front8_upper : weightedUpper p36_front8 = -4783356804778 := by decide +kernel

theorem p36_front8_private : PrivOK p36_front8 := by
  have a : groups.all (fun p => (p36_front8.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p36_front8Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p36_front8Test0 : p36_front8Keys0.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p36_front8Test2 : p36_front8Keys2.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p36_front8Test4 : p36_front8Keys4.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p36_front8Test6 : p36_front8Keys6.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p36_front8Test8 : p36_front8Keys8.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p36_front8Test10 : p36_front8Keys10.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p36_front8Test12 : p36_front8Keys12.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p36_front8Test14 : p36_front8Keys14.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p36_front8Test16 : p36_front8Keys16.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p36_front8Test18 : p36_front8Keys18.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p36_front8Test20 : p36_front8Keys20.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p36_front8Test22 : p36_front8Keys22.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p36_front8Test24 : p36_front8Keys24.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p36_front8Test26 : p36_front8Keys26.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p36_front8Test28 : p36_front8Keys28.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p36_front8Test30 : p36_front8Keys30.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p36_front8Test32 : p36_front8Keys32.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p36_front8Test34 : p36_front8Keys34.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p36_front8Test36 : p36_front8Keys36.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p36_front8Test38 : p36_front8Keys38.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p36_front8Test40 : p36_front8Keys40.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p36_front8Test42 : p36_front8Keys42.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p36_front8Test44 : p36_front8Keys44.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p36_front8Test46 : p36_front8Keys46.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p36_front8Test48 : p36_front8Keys48.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p36_front8Test50 : p36_front8Keys50.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p36_front8Test52 : p36_front8Keys52.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p36_front8Test54 : p36_front8Keys54.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p36_front8Test56 : p36_front8Keys56.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p36_front8Test58 : p36_front8Keys58.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p36_front8Test60 : p36_front8Keys60.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p36_front8Test62 : p36_front8Keys62.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p36_front8Test64 : p36_front8Keys64.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p36_front8Test66 : p36_front8Keys66.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p36_front8Test68 : p36_front8Keys68.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p36_front8Test70 : p36_front8Keys70.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p36_front8Test72 : p36_front8Keys72.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p36_front8Test74 : p36_front8Keys74.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p36_front8Test76 : p36_front8Keys76.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p36_front8Test78 : p36_front8Keys78.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p36_front8Test80 : p36_front8Keys80.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p36_front8Test82 : p36_front8Keys82.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p36_front8Test84 : p36_front8Keys84.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p36_front8Test86 : p36_front8Keys86.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p36_front8Test88 : p36_front8Keys88.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p36_front8Test90 : p36_front8Keys90.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p36_front8Test92 : p36_front8Keys92.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p36_front8Test94 : p36_front8Keys94.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p36_front8Test96 : p36_front8Keys96.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p36_front8Test98 : p36_front8Keys98.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p36_front8Test100 : p36_front8Keys100.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p36_front8Test102 : p36_front8Keys102.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p36_front8Test104 : p36_front8Keys104.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p36_front8Test106 : p36_front8Keys106.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p36_front8Test108 : p36_front8Keys108.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p36_front8Test110 : p36_front8Keys110.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p36_front8Test112 : p36_front8Keys112.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p36_front8Test114 : p36_front8Keys114.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p36_front8Test116 : p36_front8Keys116.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p36_front8Test118 : p36_front8Keys118.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p36_front8Test120 : p36_front8Keys120.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p36_front8Test122 : p36_front8Keys122.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p36_front8Test124 : p36_front8Keys124.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p36_front8Test126 : p36_front8Keys126.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p36_front8Test128 : p36_front8Keys128.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p36_front8Test130 : p36_front8Keys130.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p36_front8Test132 : p36_front8Keys132.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p36_front8Test134 : p36_front8Keys134.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p36_front8Test136 : p36_front8Keys136.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p36_front8Test138 : p36_front8Keys138.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p36_front8Test140 : p36_front8Keys140.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p36_front8Test142 : p36_front8Keys142.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p36_front8Test144 : p36_front8Keys144.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p36_front8Test146 : p36_front8Keys146.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p36_front8Test148 : p36_front8Keys148.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p36_front8Test150 : p36_front8Keys150.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p36_front8Test152 : p36_front8Keys152.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p36_front8Test154 : p36_front8Keys154.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p36_front8Test156 : p36_front8Keys156.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p36_front8Test158 : p36_front8Keys158.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel
private def p36_front8Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p36_front8Test160 : p36_front8Keys160.all (frontier36Test p36_front8 p36_front8Root p36_front8Ext) = true := by decide +kernel

theorem p36_front8_checked : Frontier36Checked p36_front8 p36_front8Root p36_front8Ext := by
  apply frontier36_of_test
  rw [show groups = p36_front8Keys0 ++ p36_front8Keys2 ++ p36_front8Keys4 ++ p36_front8Keys6 ++ p36_front8Keys8 ++ p36_front8Keys10 ++ p36_front8Keys12 ++ p36_front8Keys14 ++ p36_front8Keys16 ++ p36_front8Keys18 ++ p36_front8Keys20 ++ p36_front8Keys22 ++ p36_front8Keys24 ++ p36_front8Keys26 ++ p36_front8Keys28 ++ p36_front8Keys30 ++ p36_front8Keys32 ++ p36_front8Keys34 ++ p36_front8Keys36 ++ p36_front8Keys38 ++ p36_front8Keys40 ++ p36_front8Keys42 ++ p36_front8Keys44 ++ p36_front8Keys46 ++ p36_front8Keys48 ++ p36_front8Keys50 ++ p36_front8Keys52 ++ p36_front8Keys54 ++ p36_front8Keys56 ++ p36_front8Keys58 ++ p36_front8Keys60 ++ p36_front8Keys62 ++ p36_front8Keys64 ++ p36_front8Keys66 ++ p36_front8Keys68 ++ p36_front8Keys70 ++ p36_front8Keys72 ++ p36_front8Keys74 ++ p36_front8Keys76 ++ p36_front8Keys78 ++ p36_front8Keys80 ++ p36_front8Keys82 ++ p36_front8Keys84 ++ p36_front8Keys86 ++ p36_front8Keys88 ++ p36_front8Keys90 ++ p36_front8Keys92 ++ p36_front8Keys94 ++ p36_front8Keys96 ++ p36_front8Keys98 ++ p36_front8Keys100 ++ p36_front8Keys102 ++ p36_front8Keys104 ++ p36_front8Keys106 ++ p36_front8Keys108 ++ p36_front8Keys110 ++ p36_front8Keys112 ++ p36_front8Keys114 ++ p36_front8Keys116 ++ p36_front8Keys118 ++ p36_front8Keys120 ++ p36_front8Keys122 ++ p36_front8Keys124 ++ p36_front8Keys126 ++ p36_front8Keys128 ++ p36_front8Keys130 ++ p36_front8Keys132 ++ p36_front8Keys134 ++ p36_front8Keys136 ++ p36_front8Keys138 ++ p36_front8Keys140 ++ p36_front8Keys142 ++ p36_front8Keys144 ++ p36_front8Keys146 ++ p36_front8Keys148 ++ p36_front8Keys150 ++ p36_front8Keys152 ++ p36_front8Keys154 ++ p36_front8Keys156 ++ p36_front8Keys158 ++ p36_front8Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p36_front8Test0, p36_front8Test2, p36_front8Test4, p36_front8Test6, p36_front8Test8, p36_front8Test10, p36_front8Test12, p36_front8Test14, p36_front8Test16, p36_front8Test18, p36_front8Test20, p36_front8Test22, p36_front8Test24, p36_front8Test26, p36_front8Test28, p36_front8Test30, p36_front8Test32, p36_front8Test34, p36_front8Test36, p36_front8Test38, p36_front8Test40, p36_front8Test42, p36_front8Test44, p36_front8Test46, p36_front8Test48, p36_front8Test50, p36_front8Test52, p36_front8Test54, p36_front8Test56, p36_front8Test58, p36_front8Test60, p36_front8Test62, p36_front8Test64, p36_front8Test66, p36_front8Test68, p36_front8Test70, p36_front8Test72, p36_front8Test74, p36_front8Test76, p36_front8Test78, p36_front8Test80, p36_front8Test82, p36_front8Test84, p36_front8Test86, p36_front8Test88, p36_front8Test90, p36_front8Test92, p36_front8Test94, p36_front8Test96, p36_front8Test98, p36_front8Test100, p36_front8Test102, p36_front8Test104, p36_front8Test106, p36_front8Test108, p36_front8Test110, p36_front8Test112, p36_front8Test114, p36_front8Test116, p36_front8Test118, p36_front8Test120, p36_front8Test122, p36_front8Test124, p36_front8Test126, p36_front8Test128, p36_front8Test130, p36_front8Test132, p36_front8Test134, p36_front8Test136, p36_front8Test138, p36_front8Test140, p36_front8Test142, p36_front8Test144, p36_front8Test146, p36_front8Test148, p36_front8Test150, p36_front8Test152, p36_front8Test154, p36_front8Test156, p36_front8Test158, p36_front8Test160]

end Erdos151.Order67.Master
