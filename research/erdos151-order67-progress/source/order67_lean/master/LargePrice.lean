import order67_lean.master.EndpointPrices

/-! One dual price for at least 44 active vertices and at most 23 highs.
Both population prices are equal. Increasing the active count helps
because its coefficient is positive. With scale 10⁸ the objective is
full + 3e − D, at least 4e − D by nonnegativity of the crossing count. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def largeRates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,20221009,0,0,34769880,0,15253883,[(11,4031275)],[]⟩
 else ⟨0,0,0,0,8839812,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,30881016,0,0,34769880,0,25913891,[(10,18790799)],[]⟩
 else (if j < 57 then ⟨-95978901,0,-103907575,26628406,0,0,34769880,0,0,[(1,6046360),(10,197387)],[]⟩
 else ⟨-813262688,0,0,4967126,0,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-160920480,0,-69539760,30881016,0,0,34769880,0,25913891,[(9,22845628)],[]⟩
 else ⟨0,-365673118,-54074941,21645143,0,0,34769880,0,0,[(10,5215831)],[]⟩)
 else (if j < 62 then ⟨0,-813262688,0,4967126,0,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-551103142,-85743359,33149520,1620360,0,34769880,0,29802754,[(9,26084746)],[]⟩
 else ⟨-77911813,0,-116675054,21961516,2450347,0,40990979,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-406631344,0,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-134565732,0,-139079520,30881016,0,0,34769880,0,0,[(3,2349643),(9,1681632)],[]⟩)
 else (if j < 117 then ⟨-69782345,-431288480,-80884034,19929149,0,0,34769880,0,0,[(9,5099174)],[]⟩
 else (if j < 118 then ⟨-9934251,-803328437,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-162435922,-635331059,-155283119,33149520,1620360,0,34769880,0,29802754,[(8,4031275)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-250535412,-80884034,19929149,0,0,34769880,0,0,[(9,7820919)],[]⟩
 else ⟨0,-406631344,0,4967126,0,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-393199070,-124496281,30718980,3240720,0,34769880,0,28992574,[(8,34727700)],[]⟩
 else (if j < 169 then ⟨-154090560,0,-175495504,25124279,0,0,45404886,0,0,[],[]⟩
 else ⟨-271087563,0,0,4967126,0,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-170934448,0,-193033582,28283400,2597616,0,34769880,0,0,[(8,4031275)],[]⟩
 else ⟨-74710533,-421189519,-121326052,18677633,0,0,34769880,0,0,[(8,5960751)],[]⟩)
 else (if j < 174 then ⟨-24769197,-763724294,0,4967126,0,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-180328432,-683773955,-224822879,33149520,1620360,0,34769880,0,29802754,[(7,34839081)],[]⟩
 else ⟨-74710533,-247950026,-121326052,18677633,0,0,34769880,0,0,[(8,9022715)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-19868503,-396697093,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-159471469,-437038991,-185286098,29297785,4606223,0,34769880,0,28936882,[(7,41467865)],[]⟩)
 else (if j < 181 then ⟨0,-190203528,-121326052,18604315,0,0,34769880,0,13637189,[(8,10629172)],[]⟩
 else (if j < 182 then ⟨0,-271087563,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨0,-417278962,-185286098,30637962,4131918,0,34769880,0,29802754,[(7,41151712)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-146192647,0,-194923530,21352148,3013293,0,48730882,0,0,[],[]⟩
 else ⟨-203315672,0,0,4967126,0,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-247507918,0,-317047678,34769880,0,0,34769880,448108591,29802754,[(7,4031275)],[]⟩
 else (if j < 229 then ⟨-112065799,-489726551,-161768069,18677633,0,0,35811891,0,0,[(9,2989265)],[]⟩
 else ⟨-73592924,-592483916,0,4967126,0,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-224822879,-825245301,-294362640,33149520,1620360,0,34769880,0,29802754,[(7,4031275)],[]⟩
 else ⟨-112065799,-300896175,-161768069,18677633,0,0,35811891,0,0,[(7,7527862)],[]⟩)
 else (if j < 234 then ⟨-68692230,-337939115,0,4967126,0,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-196491416,-509976490,-256284182,29989818,3240720,0,34769880,0,28263412,[(3,705795),(7,3325480)],[]⟩
 else ⟨-110676451,-236331810,-161768069,18330296,0,0,34769880,0,0,[(7,9833560)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-63791535,-249823718,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-199083992,-460494317,-247048131,29827782,4212936,0,34769880,0,29073592,[(4,1289191),(6,49022773)],[]⟩)
 else (if j < 241 then ⟨0,-204562147,-161768069,18251224,0,0,34769880,0,13284098,[(7,11679375)],[]⟩
 else (if j < 242 then ⟨0,-203315672,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨0,-430725908,-247048131,30881016,3441306,0,34769880,0,29355197,[(6,50285492)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-182316678,0,-232626473,17145763,3130968,0,34769880,0,0,[(5,9107925)],[]⟩
 else ⟨-162652538,0,0,4967126,0,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-188500880,-491344607,-202210086,19916800,0,0,39754962,0,14949675,[(6,1061084)],[]⟩
 else (if j < 288 then ⟨-122416651,-323596086,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-167227083,-341510390,-202210086,18472846,0,0,34769880,0,13505720,[(6,5944300)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-122416651,-223006368,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-164508207,-294007853,-202210086,19099939,0,0,36934847,0,14132814,[(6,6685419)],[]⟩)
 else (if j < 294 then ⟨-122416651,-189476462,0,4967126,0,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-239270403,-513756882,-308810163,28288441,6481440,0,34769880,0,29802754,[(10,4031275)],[]⟩
 else ⟨-168619779,-260605048,-202210086,19099939,0,0,36598351,0,0,[(6,8680726)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-336155043,-119276911,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-239270403,-482403540,-308810163,29908800,4861080,0,34769880,0,29802754,[(10,4031275)],[]⟩)
 else (if j < 301 then ⟨0,-245423620,-202210086,19482752,0,0,34769880,0,0,[(4,9422914)],[]⟩
 else (if j < 302 then ⟨0,-162652538,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨0,-451665686,-308810163,30881016,3888864,0,34769880,0,29802754,[(10,4031275)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨-128257597,0,-431721610,19015358,19785797,0,99901225,0,0,[],[]⟩
 else ⟨-150445159,0,0,4967126,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨-183774929,-805943698,-425459674,29296379,9504777,0,84294677,0,0,[],[]⟩
 else (if j < 344 then ⟨-15708125,-824130329,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-141231341,-542725731,-330829686,23978430,5985920,0,64719120,0,0,[(11,1740440)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨-15708125,-419919227,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-97453504,-345731866,-305034021,18506200,9504777,0,61204906,0,0,[],[]⟩)
 else (if j < 352 then ⟨-15708125,-285182193,0,4967126,0,0,0,0,0,[],[]⟩
 else (if j < 353 then ⟨-71574267,-246319869,-286996133,14585526,12247856,0,59500840,0,0,[(5,17384415)],[]⟩
 else ⟨-15708125,-217813676,0,4967126,0,0,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨-136955803,-153119596,-286996133,10387288,11138836,0,38271809,0,0,[(5,30741770)],[]⟩
 else ⟨-15708125,-177392565,0,4967126,0,0,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-137684008,-286996133,8499167,12944303,0,37941192,0,0,[(5,36223256)],[]⟩
 else (if j < 392 then ⟨0,-150445159,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-178795056,0,-476410569,22099753,16701402,0,153157839,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-145983138,0,0,4967126,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨-217556997,-1185248659,-480179005,28648449,9887590,0,111171481,0,0,[],[]⟩
 else ⟨-52916755,-704381441,0,4967126,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨-210949410,-731867753,-448840547,27822501,9887590,0,91240324,0,0,[],[]⟩
 else (if j < 404 then ⟨-52916755,-378649098,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-117592463,-374396350,-376986024,14449429,16701402,0,74126786,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨-52916755,-270071650,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-111061520,-320639518,-362560409,13633061,16701402,0,73093343,0,0,[],[]⟩)
 else (if j < 412 then ⟨-52916755,-215782926,0,4967126,0,0,0,0,0,[],[]⟩
 else (if j < 413 then ⟨-129265792,-325379789,-364047448,16437748,14584794,0,76098708,0,0,[],[]⟩
 else ⟨-346554820,-65754466,0,4967126,0,0,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨-127983926,-302045163,-356797326,16534232,13557923,0,73082878,0,0,[],[]⟩
 else ⟨-52916755,-161494202,0,4967126,0,0,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-287132097,-354591886,16901805,12822776,0,71759614,0,0,[(4,25102405)],[]⟩
 else (if j < 452 then ⟨0,-103407775,0,0,4967126,0,0,0,0,[],[]⟩
 else ⟨-216994935,-1273491940,-520610075,22099753,16701402,0,123185297,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-121815247,-740018758,0,11810042,0,0,0,0,0,[],[]⟩
 else ⟨-216994935,-798951655,-500304663,22099753,16701402,0,129276921,0,0,[],[]⟩)
 else (if j < 460 then ⟨-108860660,-398530536,0,9650945,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨-194214526,-525100668,-494042727,16404651,22396504,0,109296252,0,0,[],[]⟩
 else ⟨-90125385,-230155354,0,4967126,0,0,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨-204678479,-523774902,-472385221,20560196,16701402,0,99942501,0,0,[(2,16592357)],[]⟩
 else ⟨-90125385,-195147862,0,4967126,0,0,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨-182077661,-422562111,-454191275,16103193,19965205,0,102862567,0,0,[],[]⟩
 else (if j < 472 then ⟨-90125385,-174143367,0,4967126,0,0,0,0,0,[],[]⟩
 else ⟨-195501170,-425855298,-453832355,18868769,17789931,0,60391462,0,0,[(1,69153967)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨-271222359,-46792037,0,0,4967126,0,0,0,0,[],[]⟩
 else ⟨-180726759,-381373435,-433148914,17391205,17051455,0,98368731,0,0,[],[]⟩)
 else (if j < 480 then ⟨-671464888,-24514365,0,0,4967126,0,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-225825313,-382004254,4537008,21381542,0,60010236,0,0,[(3,64669211)],[]⟩
 else ⟨0,-107866743,0,0,4967126,0,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-260999313,-672633566,-805245557,21487797,17313359,0,38801156,0,0,[],[]⟩
 else ⟨-155925957,-263059179,0,8353627,5251093,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-206928344,-536830471,-534596189,10033136,28768020,0,228415180,0,0,[],[]⟩
 else (if j < 520 then ⟨-147176013,-235955303,0,8232100,2626450,0,0,0,0,[],[]⟩
 else ⟨-206928344,-501303631,-528334253,10033136,28768020,0,144330963,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨-157673432,-242844982,0,10516493,0,0,0,0,0,[],[]⟩
 else ⟨-210710385,-477781070,-522072317,10978646,27822509,0,147363785,0,0,[],[]⟩)
 else (if j < 528 then ⟨-128032356,-154294288,0,5141711,344735,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-205897782,-446086774,-500155541,11340980,25894692,0,142507838,0,0,[],[]⟩
 else ⟨-111267494,-79910034,0,0,0,0,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-225392800,-464117904,-509548445,14649250,24151906,0,155209013,0,0,[],[]⟩
 else ⟨-204918076,-57632362,0,0,0,0,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-430790671,-365215903,-471694516,14612259,17879908,0,117318093,0,0,[],[]⟩
 else (if j < 540 then ⟨-530425166,-35354690,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-278052762,-449523024,2148523,26648395,0,82682865,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-90362521,0,0,0,0,0,0,0,[],[]⟩
 else ⟨-274289129,-574133595,0,14865725,20537751,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-282026244,-661129774,-583494680,16643045,22158111,0,38801156,0,0,[],[]⟩
 else (if j < 580 then ⟨-257025321,-524888942,0,13517929,22158111,0,0,0,0,[],[]⟩
 else ⟨-232094645,-491320100,-562625779,4143441,34657715,0,196731299,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨-253712245,-504722702,0,12401541,26177214,0,0,0,0,[],[]⟩
 else ⟨-234454823,-483178091,-559797002,5323530,33477626,0,201685955,0,0,[],[]⟩)
 else (if j < 588 then ⟨-264405550,-500800348,0,14972103,23709418,0,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-236519696,-474740778,-559797002,6355966,32445189,0,204783265,0,0,[],[]⟩
 else ⟨-172705455,-254601754,0,0,23984935,0,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-237876520,-465595415,-559797002,7034378,31766777,0,206818501,0,0,[],[]⟩
 else ⟨-412518166,-127971245,0,0,15690055,0,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-431039736,-466816483,-559797002,12896006,25905150,0,224403382,0,0,[],[]⟩
 else (if j < 600 then ⟨-932708729,-97878122,0,0,14290702,0,0,0,0,[],[]⟩
 else ⟨0,-94316374,-505528319,0,14786448,0,197021881,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-298864025,0,0,29396994,0,0,0,0,[],[]⟩
 else ⟨-280703667,-457250299,0,8595433,23778471,0,0,0,0,[],[]⟩)
 else (if j < 641 then ⟨-272437726,-501227940,-614754378,743734,38057422,0,38801156,0,0,[],[]⟩
 else (if j < 644 then ⟨-400415394,-766446875,0,20004337,34129313,0,0,0,0,[],[]⟩
 else ⟨-264488188,-489257654,-610045559,9684,38791471,0,38801156,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨-348054020,-643488895,0,18544017,0,0,0,0,0,[],[⟨2,1,286,14312947⟩]⟩
 else ⟨-267247052,-474165398,-770550097,7395911,30022207,0,38801156,0,0,[],[]⟩)
 else (if j < 652 then ⟨-267247052,-474165398,0,7395911,30022207,0,0,0,0,[],[]⟩
 else (if j < 653 then ⟨-235972359,-393090421,-722543662,4155191,28684973,0,38801156,0,0,[],[]⟩
 else ⟨-219586756,-372178283,0,0,18515883,0,0,0,0,[],[⟨3,1,432,4474719⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-228829695,-161101498,-767589693,3824579,13242334,0,38801156,0,0,[],[]⟩
 else ⟨-232966607,-392895748,0,0,34170014,0,0,0,0,[],[]⟩)
 else (if j < 661 then ⟨0,-126163693,-839350571,0,15867881,0,38801156,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-407236822,0,0,35944533,0,0,0,0,[],[]⟩
 else ⟨-292143777,-343342122,0,7470838,0,0,0,0,0,[],[⟨1,1,162,17898369⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨-462359887,-796182011,0,22386324,33947961,0,0,0,0,[],[]⟩
 else ⟨-298810835,-420323072,0,1614729,31590016,0,0,0,0,[],[]⟩)
 else (if j < 717 then ⟨-300741073,-447335404,0,0,36115030,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨-307578665,-483449827,0,0,39444787,0,0,0,0,[],[]⟩
 else ⟨0,-508925716,0,0,42014650,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨-738549053,-1449416237,0,36396655,0,0,0,0,0,[],[⟨1,2,186,57589652⟩]⟩
 else (if j < 769 then ⟨-723976666,-1362879936,0,40379407,0,0,0,0,0,[],[⟨1,2,186,49221770⟩]⟩
 else ⟨-675292672,-1222910080,0,31532054,0,0,0,0,0,[],[⟨1,2,186,53533056⟩]⟩))
 else (if j < 777 then ⟨-673460825,-1190580770,0,38114359,0,0,0,0,0,[],[⟨1,2,186,44451342⟩]⟩
 else (if j < 781 then ⟨-398751900,-609334674,0,0,0,0,0,0,0,[],[⟨1,2,186,47243187⟩]⟩
 else ⟨0,-649109287,0,0,0,0,0,0,0,[],[⟨1,2,186,50834387⟩]⟩))))))))

def largeBook : Book := ⟨23,false,false,-813262688,-813262688,1188819048,300000000,-100000000,0,0,4967126,⟨113,26,14,1,0,0,1,0⟩,largeRates⟩

theorem largePriv : PrivOK largeBook := by
  have a : groups.all (fun p => (largeBook.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

def largeKeys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
theorem largeTest0 : largeKeys0.all (test largeBook) = true := by decide +kernel
def largeKeys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
theorem largeTest2 : largeKeys2.all (test largeBook) = true := by decide +kernel
def largeKeys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
theorem largeTest4 : largeKeys4.all (test largeBook) = true := by decide +kernel
def largeKeys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
theorem largeTest6 : largeKeys6.all (test largeBook) = true := by decide +kernel
def largeKeys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
theorem largeTest8 : largeKeys8.all (test largeBook) = true := by decide +kernel
def largeKeys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
theorem largeTest10 : largeKeys10.all (test largeBook) = true := by decide +kernel
def largeKeys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
theorem largeTest12 : largeKeys12.all (test largeBook) = true := by decide +kernel
def largeKeys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
theorem largeTest14 : largeKeys14.all (test largeBook) = true := by decide +kernel
def largeKeys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
theorem largeTest16 : largeKeys16.all (test largeBook) = true := by decide +kernel
def largeKeys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
theorem largeTest18 : largeKeys18.all (test largeBook) = true := by decide +kernel
def largeKeys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
theorem largeTest20 : largeKeys20.all (test largeBook) = true := by decide +kernel
def largeKeys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
theorem largeTest22 : largeKeys22.all (test largeBook) = true := by decide +kernel
def largeKeys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
theorem largeTest24 : largeKeys24.all (test largeBook) = true := by decide +kernel
def largeKeys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
theorem largeTest26 : largeKeys26.all (test largeBook) = true := by decide +kernel
def largeKeys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
theorem largeTest28 : largeKeys28.all (test largeBook) = true := by decide +kernel
def largeKeys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
theorem largeTest30 : largeKeys30.all (test largeBook) = true := by decide +kernel
def largeKeys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
theorem largeTest32 : largeKeys32.all (test largeBook) = true := by decide +kernel
def largeKeys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
theorem largeTest34 : largeKeys34.all (test largeBook) = true := by decide +kernel
def largeKeys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
theorem largeTest36 : largeKeys36.all (test largeBook) = true := by decide +kernel
def largeKeys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
theorem largeTest38 : largeKeys38.all (test largeBook) = true := by decide +kernel
def largeKeys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
theorem largeTest40 : largeKeys40.all (test largeBook) = true := by decide +kernel
def largeKeys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
theorem largeTest42 : largeKeys42.all (test largeBook) = true := by decide +kernel
def largeKeys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
theorem largeTest44 : largeKeys44.all (test largeBook) = true := by decide +kernel
def largeKeys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
theorem largeTest46 : largeKeys46.all (test largeBook) = true := by decide +kernel
def largeKeys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
theorem largeTest48 : largeKeys48.all (test largeBook) = true := by decide +kernel
def largeKeys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
theorem largeTest50 : largeKeys50.all (test largeBook) = true := by decide +kernel
def largeKeys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
theorem largeTest52 : largeKeys52.all (test largeBook) = true := by decide +kernel
def largeKeys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
theorem largeTest54 : largeKeys54.all (test largeBook) = true := by decide +kernel
def largeKeys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
theorem largeTest56 : largeKeys56.all (test largeBook) = true := by decide +kernel
def largeKeys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
theorem largeTest58 : largeKeys58.all (test largeBook) = true := by decide +kernel
def largeKeys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
theorem largeTest60 : largeKeys60.all (test largeBook) = true := by decide +kernel
def largeKeys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
theorem largeTest62 : largeKeys62.all (test largeBook) = true := by decide +kernel
def largeKeys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
theorem largeTest64 : largeKeys64.all (test largeBook) = true := by decide +kernel
def largeKeys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
theorem largeTest66 : largeKeys66.all (test largeBook) = true := by decide +kernel
def largeKeys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
theorem largeTest68 : largeKeys68.all (test largeBook) = true := by decide +kernel
def largeKeys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
theorem largeTest70 : largeKeys70.all (test largeBook) = true := by decide +kernel
def largeKeys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
theorem largeTest72 : largeKeys72.all (test largeBook) = true := by decide +kernel
def largeKeys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
theorem largeTest74 : largeKeys74.all (test largeBook) = true := by decide +kernel
def largeKeys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
theorem largeTest76 : largeKeys76.all (test largeBook) = true := by decide +kernel
def largeKeys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
theorem largeTest78 : largeKeys78.all (test largeBook) = true := by decide +kernel
def largeKeys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
theorem largeTest80 : largeKeys80.all (test largeBook) = true := by decide +kernel
def largeKeys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
theorem largeTest82 : largeKeys82.all (test largeBook) = true := by decide +kernel
def largeKeys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
theorem largeTest84 : largeKeys84.all (test largeBook) = true := by decide +kernel
def largeKeys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
theorem largeTest86 : largeKeys86.all (test largeBook) = true := by decide +kernel
def largeKeys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
theorem largeTest88 : largeKeys88.all (test largeBook) = true := by decide +kernel
def largeKeys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
theorem largeTest90 : largeKeys90.all (test largeBook) = true := by decide +kernel
def largeKeys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
theorem largeTest92 : largeKeys92.all (test largeBook) = true := by decide +kernel
def largeKeys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
theorem largeTest94 : largeKeys94.all (test largeBook) = true := by decide +kernel
def largeKeys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
theorem largeTest96 : largeKeys96.all (test largeBook) = true := by decide +kernel
def largeKeys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
theorem largeTest98 : largeKeys98.all (test largeBook) = true := by decide +kernel
def largeKeys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
theorem largeTest100 : largeKeys100.all (test largeBook) = true := by decide +kernel
def largeKeys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
theorem largeTest102 : largeKeys102.all (test largeBook) = true := by decide +kernel
def largeKeys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
theorem largeTest104 : largeKeys104.all (test largeBook) = true := by decide +kernel
def largeKeys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
theorem largeTest106 : largeKeys106.all (test largeBook) = true := by decide +kernel
def largeKeys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
theorem largeTest108 : largeKeys108.all (test largeBook) = true := by decide +kernel
def largeKeys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
theorem largeTest110 : largeKeys110.all (test largeBook) = true := by decide +kernel
def largeKeys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
theorem largeTest112 : largeKeys112.all (test largeBook) = true := by decide +kernel
def largeKeys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
theorem largeTest114 : largeKeys114.all (test largeBook) = true := by decide +kernel
def largeKeys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
theorem largeTest116 : largeKeys116.all (test largeBook) = true := by decide +kernel
def largeKeys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
theorem largeTest118 : largeKeys118.all (test largeBook) = true := by decide +kernel
def largeKeys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
theorem largeTest120 : largeKeys120.all (test largeBook) = true := by decide +kernel
def largeKeys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
theorem largeTest122 : largeKeys122.all (test largeBook) = true := by decide +kernel
def largeKeys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
theorem largeTest124 : largeKeys124.all (test largeBook) = true := by decide +kernel
def largeKeys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
theorem largeTest126 : largeKeys126.all (test largeBook) = true := by decide +kernel
def largeKeys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
theorem largeTest128 : largeKeys128.all (test largeBook) = true := by decide +kernel
def largeKeys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
theorem largeTest130 : largeKeys130.all (test largeBook) = true := by decide +kernel
def largeKeys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
theorem largeTest132 : largeKeys132.all (test largeBook) = true := by decide +kernel
def largeKeys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
theorem largeTest134 : largeKeys134.all (test largeBook) = true := by decide +kernel
def largeKeys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
theorem largeTest136 : largeKeys136.all (test largeBook) = true := by decide +kernel
def largeKeys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
theorem largeTest138 : largeKeys138.all (test largeBook) = true := by decide +kernel
def largeKeys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
theorem largeTest140 : largeKeys140.all (test largeBook) = true := by decide +kernel
def largeKeys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
theorem largeTest142 : largeKeys142.all (test largeBook) = true := by decide +kernel
def largeKeys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
theorem largeTest144 : largeKeys144.all (test largeBook) = true := by decide +kernel
def largeKeys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
theorem largeTest146 : largeKeys146.all (test largeBook) = true := by decide +kernel
def largeKeys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
theorem largeTest148 : largeKeys148.all (test largeBook) = true := by decide +kernel
def largeKeys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
theorem largeTest150 : largeKeys150.all (test largeBook) = true := by decide +kernel
def largeKeys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
theorem largeTest152 : largeKeys152.all (test largeBook) = true := by decide +kernel
def largeKeys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
theorem largeTest154 : largeKeys154.all (test largeBook) = true := by decide +kernel
def largeKeys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
theorem largeTest156 : largeKeys156.all (test largeBook) = true := by decide +kernel
def largeKeys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
theorem largeTest158 : largeKeys158.all (test largeBook) = true := by decide +kernel
def largeKeys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
theorem largeTest160 : largeKeys160.all (test largeBook) = true := by decide +kernel

theorem largeChecked : Checked largeBook := by
  apply checked
  rw [show groups = largeKeys0 ++ largeKeys2 ++ largeKeys4 ++ largeKeys6 ++ largeKeys8 ++ largeKeys10 ++ largeKeys12 ++ largeKeys14 ++ largeKeys16 ++ largeKeys18 ++ largeKeys20 ++ largeKeys22 ++ largeKeys24 ++ largeKeys26 ++ largeKeys28 ++ largeKeys30 ++ largeKeys32 ++ largeKeys34 ++ largeKeys36 ++ largeKeys38 ++ largeKeys40 ++ largeKeys42 ++ largeKeys44 ++ largeKeys46 ++ largeKeys48 ++ largeKeys50 ++ largeKeys52 ++ largeKeys54 ++ largeKeys56 ++ largeKeys58 ++ largeKeys60 ++ largeKeys62 ++ largeKeys64 ++ largeKeys66 ++ largeKeys68 ++ largeKeys70 ++ largeKeys72 ++ largeKeys74 ++ largeKeys76 ++ largeKeys78 ++ largeKeys80 ++ largeKeys82 ++ largeKeys84 ++ largeKeys86 ++ largeKeys88 ++ largeKeys90 ++ largeKeys92 ++ largeKeys94 ++ largeKeys96 ++ largeKeys98 ++ largeKeys100 ++ largeKeys102 ++ largeKeys104 ++ largeKeys106 ++ largeKeys108 ++ largeKeys110 ++ largeKeys112 ++ largeKeys114 ++ largeKeys116 ++ largeKeys118 ++ largeKeys120 ++ largeKeys122 ++ largeKeys124 ++ largeKeys126 ++ largeKeys128 ++ largeKeys130 ++ largeKeys132 ++ largeKeys134 ++ largeKeys136 ++ largeKeys138 ++ largeKeys140 ++ largeKeys142 ++ largeKeys144 ++ largeKeys146 ++ largeKeys148 ++ largeKeys150 ++ largeKeys152 ++ largeKeys154 ++ largeKeys156 ++ largeKeys158 ++ largeKeys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, largeTest0, largeTest2, largeTest4, largeTest6, largeTest8, largeTest10, largeTest12, largeTest14, largeTest16, largeTest18, largeTest20, largeTest22, largeTest24, largeTest26, largeTest28, largeTest30, largeTest32, largeTest34, largeTest36, largeTest38, largeTest40, largeTest42, largeTest44, largeTest46, largeTest48, largeTest50, largeTest52, largeTest54, largeTest56, largeTest58, largeTest60, largeTest62, largeTest64, largeTest66, largeTest68, largeTest70, largeTest72, largeTest74, largeTest76, largeTest78, largeTest80, largeTest82, largeTest84, largeTest86, largeTest88, largeTest90, largeTest92, largeTest94, largeTest96, largeTest98, largeTest100, largeTest102, largeTest104, largeTest106, largeTest108, largeTest110, largeTest112, largeTest114, largeTest116, largeTest118, largeTest120, largeTest122, largeTest124, largeTest126, largeTest128, largeTest130, largeTest132, largeTest134, largeTest136, largeTest138, largeTest140, largeTest142, largeTest144, largeTest146, largeTest148, largeTest150, largeTest152, largeTest154, largeTest156, largeTest158, largeTest160]

theorem large_price {G : Host} {r : V → Nat} (k : K4Free G) (cap : Cap G)
    (hi : highCount G ≤ 23) (large : 44 ≤ supportSize G)
    (L : Links G r) (h : LowerPrices.Inputs L) : 4 * exc (J G) - debt G ≤ 21 := by
  let c := { largeBook with H := highCount G }
  have b : Checked c := population_le (c := largeBook) hi (by decide) largeChecked
  have eq : value c G r = full G := by
    apply total_congr
    intro v
    have mk : degree G v - bareDegree G v = degree (marked G) v := by
      have := degree_split G v
      omega
    have mode : c.slice = false := rfl
    by_cases a : active G v <;> simp [points,mode,key,mk,keep,a]
  have u := price_bound k cap rfl L h b largePriv
  rw [eq] at u
  change 100000000 * full G +
    ((-813262688) * (highCount G : Int) + (-813262688) * (67 - (highCount G : Int)) + 0 - 0) +
    (1188819048 * (supportSize G : Int) + 300000000 * exc (J G) +
    (-100000000) * debt G) ≤ largeBook.f.correction - 0 at u
  rw [show largeBook.f.correction = 210494 by decide +kernel] at u
  have := crossing_identity k
  have := crossing_nonneg G
  omega

end Erdos151.Order67.Master
