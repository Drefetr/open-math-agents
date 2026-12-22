import order67_lean.master.SecCheck

/-! Integer prices for the final order 28 cells with 34 highs. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def p34_sec2Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,1494576179,0,1494576179,0,0,[(1,9463264575)],[]⟩
 else ⟨0,0,0,0,66423070638,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,0,1494576179,0,4380266518,0,0,[(10,8516938117)],[]⟩
 else (if j < 57 then ⟨0,0,-2989152358,0,1494576179,0,10957840754,0,0,[],[]⟩
 else ⟨-7544661324927,0,0,0,1494576179,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨0,0,-2989152358,0,1494576179,0,7657738835,0,0,[(9,7360316891)],[]⟩
 else ⟨0,-1085951459506,0,0,1494576179,0,1494576179,0,0,[(6,2365816144),(10,7097448431)],[]⟩)
 else (if j < 62 then ⟨0,-7899306618868,0,0,1494576179,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-1085951459506,0,0,1494576179,0,3218007266,0,0,[(9,9463264575)],[]⟩
 else ⟨-2989152358,0,-5978304716,0,1494576179,0,10957840754,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-3129523701709,0,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨-2989152358,0,-5978304716,0,1494576179,0,13242907527,0,0,[(10,4731632287)],[]⟩)
 else (if j < 117 then ⟨0,-1182804590356,-2989152358,0,1494576179,0,10957840754,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-6674914380628,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨0,-1182804590356,-2989152358,0,1494576179,0,6227869097,0,0,[(8,8280356503)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-1082962307149,0,0,1494576179,0,1494576179,0,0,[(6,2365816144),(10,7097448431)],[]⟩
 else ⟨0,-3545390678918,0,0,1494576179,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-1082962307149,0,0,1494576179,0,2263537725,0,0,[(8,10646172647)],[]⟩
 else (if j < 169 then ⟨-5978304716,0,-8967457073,0,1494576179,0,8376950415,0,0,[(11,2580890339)],[]⟩
 else ⟨-1657811160637,0,0,0,1494576179,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-5978304716,0,-8967457073,0,1494576179,0,20649433486,0,0,[(8,3548724216)],[]⟩
 else ⟨-2989152358,-1285636025922,-5978304716,0,1494576179,0,10957840754,0,0,[],[]⟩)
 else (if j < 174 then ⟨-2989152358,-5444543837672,0,0,1494576179,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-2989152358,-1285636025922,-5978304716,0,1494576179,0,10843695396,0,0,[(10,4731632287)],[]⟩
 else ⟨0,-1182804590356,-2989152358,0,1494576179,0,10957840754,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2963805401432,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨0,-1182804590356,-2989152358,0,1494576179,0,4366033413,0,0,[(7,9463264575)],[]⟩)
 else (if j < 181 then ⟨0,-1079973154791,0,0,1494576179,0,45508749344,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-2134899821114,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨0,-1079973154791,0,0,1494576179,0,1494576179,0,0,[(7,12167054453)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-8967457073,0,-11956609431,0,1494576179,0,9065187839,0,0,[(5,1892652915)],[]⟩
 else ⟨-921954890101,0,0,0,1494576179,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-8967457073,0,-11956609431,0,1494576179,0,34044474121,0,0,[(9,1051473842)],[]⟩
 else (if j < 229 then ⟨-5978304716,-1342680188569,-8967457073,0,1494576179,0,1494576179,0,0,[(3,9463264575)],[]⟩
 else ⟨-961149905193,-1342680188569,0,0,1494576179,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-5978304716,-1342680188569,-8967457073,0,1494576179,0,20140191074,0,0,[(8,3548724216)],[]⟩
 else ⟨-2989152358,-1285636025922,-5978304716,0,1494576179,0,10957840754,0,0,[],[]⟩)
 else (if j < 234 then ⟨-2989152358,-2379230971588,0,0,1494576179,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-2989152358,-1285636025922,-5978304716,0,1494576179,0,8692953949,0,0,[(11,4301483898)],[]⟩
 else ⟨0,-1182804590356,-2989152358,0,1494576179,0,10957840754,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1767583530545,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨0,-1182804590356,-2989152358,0,1494576179,0,2824622264,0,0,[(6,11040475337)],[]⟩)
 else (if j < 241 then ⟨0,-1079973154791,0,0,1494576179,0,31750273012,0,0,[],[]⟩
 else (if j < 242 then ⟨0,-1460265233845,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨0,-1079973154791,0,0,1494576179,0,1494576179,0,0,[(6,12341375138)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-11956609431,0,-24409026364,0,1494576179,0,10957840754,0,0,[],[]⟩
 else ⟨-480441127779,0,0,0,1494576179,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-8967457073,-1399724351217,-11956609431,0,1494576179,0,7803419229,0,0,[(3,3154421525)],[]⟩
 else (if j < 288 then ⟨-8967457073,-2965867837614,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨-5978304716,-1342680188569,-8967457073,0,1494576179,0,10061020657,0,0,[(5,896820097)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-305303105260,-1342680188569,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨-2989152358,-1285636025922,-5978304716,0,1494576179,0,1494576179,0,0,[(5,9463264575)],[]⟩)
 else (if j < 294 then ⟨-171946821083,-1285636025922,0,0,1494576179,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-2989152358,-1285636025922,-5978304716,0,1494576179,0,5486872095,7393363713,0,[(10,5470968659)],[]⟩
 else ⟨0,-1182804590356,-2989152358,0,1494576179,0,1494576179,0,0,[(5,11024344335)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-69115385518,-1182804590356,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨0,-1182804590356,-2989152358,0,1494576179,0,1494576179,39510924071,0,[(10,9463264575)],[]⟩)
 else (if j < 301 then ⟨0,-1087971700745,0,0,1494576179,0,6191394904,0,0,[(5,12585424096)],[]⟩
 else (if j < 302 then ⟨0,-1079973154791,0,0,1494576179,0,0,0,0,[],[]⟩
 else ⟨0,-1087971700745,0,0,1494576179,0,1494576179,31705525268,0,[(10,9463264575)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨445363212927,0,-241750624795,10957840754,0,0,77873578166,0,0,[],[]⟩
 else ⟨-27793943088,0,0,1494576179,0,1494576179,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨424439146422,-1245236441108,-213856638572,10957840754,0,1494576179,47326917487,0,0,[],[]⟩
 else (if j < 344 then ⟨1032023088565,-5802559538530,0,4499182099,0,499909122,0,0,0,[],[]⟩
 else ⟨470606503423,-1027540437272,-124511076928,5560565173,5397275580,1494576179,31571933019,0,0,[(4,4731632287)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨1035135869424,-2620083147703,0,1494576179,0,1494576179,0,0,0,[],[]⟩
 else ⟨480481431380,-909648613306,-116357592871,4699843223,6257997530,1494576179,13899763722,0,0,[(4,11184708475)],[]⟩)
 else (if j < 352 then ⟨1038125021782,-1529102095793,0,1494576179,0,1494576179,0,0,0,[],[]⟩
 else (if j < 353 then ⟨518202383526,-747507853748,-87319590672,358368250,10599472504,1494576179,4478912534,0,0,[(4,22249369097)],[]⟩
 else ⟨1041114174140,-982116993658,0,1494576179,0,1494576179,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨524058481883,-660576629290,-82180228815,0,10957840754,1494576179,1494576179,0,0,[(4,24989448023)],[]⟩
 else ⟨1079973154791,-588164580506,0,0,1494576179,0,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-591727679381,-79191076457,0,10957840754,1494576179,1494576179,0,0,[(4,26940797724)],[]⟩
 else (if j < 392 then ⟨0,-405240367946,0,0,1494576179,1494576179,0,0,0,[],[]⟩
 else ⟨442374060569,0,-263666306302,10957840754,0,0,130144300509,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨259758405119,0,0,1494576179,0,1494576179,0,0,0,[],[]⟩
 else (if j < 397 then ⟨445363212927,-1364130075720,-241750624795,10957840754,0,0,74821396523,0,0,[],[]⟩
 else ⟨1005161926845,-4974854114512,0,5493849156,0,1494576179,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨467617351065,-1126496378341,-127500229286,5560565173,5397275580,1494576179,55866169707,0,0,[],[]⟩
 else (if j < 404 then ⟨1032023088565,-2272520596879,0,4499182099,0,499909122,0,0,0,[],[]⟩
 else ⟨515091024810,-905208003460,-91147685889,0,7998374042,1494576179,17285321949,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨1035135869424,-1323919697271,0,1494576179,0,1494576179,0,0,0,[],[]⟩
 else ⟨515213231168,-814136163889,-90308743030,358368250,10599472504,1494576179,15789327944,0,0,[(3,23356982413)],[]⟩)
 else (if j < 412 then ⟨1038125021782,-845030191763,0,1494576179,0,1494576179,0,0,0,[],[]⟩
 else (if j < 413 then ⟨521069329525,-741057225250,-85169381173,0,10957840754,1494576179,4964510364,0,0,[(3,27010420981)],[]⟩
 else ⟨1076984002433,-500304763188,0,0,1494576179,0,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨524058481883,-660576629290,-82180228815,0,10957840754,1494576179,6930826440,0,0,[(3,29612220582)],[]⟩
 else ⟨1044103326497,-363151533897,0,1494576179,0,1494576179,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-617934914147,-79191076457,0,10957840754,1494576179,1494576179,0,0,[(3,28615836462)],[]⟩
 else (if j < 452 then ⟨0,-201985720267,0,0,1494576179,1494576179,0,0,0,[],[]⟩
 else ⟨442374060569,-1483023710331,-263666306302,10957840754,0,0,134472900670,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-1031733398782,-6673606431798,0,259732120815,0,1494576179,0,0,0,[],[]⟩
 else ⟨478255766308,-1276246966738,-175965518033,6846271581,4111569173,0,77936383232,0,0,[],[]⟩)
 else (if j < 460 then ⟨1005161926845,-1901214731185,0,5493849156,0,1494576179,0,0,0,[],[]⟩
 else (if j < 461 then ⟨509234926453,-1023169176372,-96287047746,358368250,10599472504,1494576179,51530101889,0,0,[(2,16467312720)],[]⟩
 else ⟨1008151079203,-1155885634938,0,5493849156,0,1494576179,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨515091024810,-911843673382,-91147685889,0,10957840754,1494576179,25470675211,0,0,[],[]⟩
 else ⟨1035135869424,-731749552543,0,1494576179,0,1494576179,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨518080177167,-807685535391,-88158533531,0,10957840754,1494576179,19286677409,0,0,[],[]⟩
 else (if j < 472 then ⟨1038125021782,-495808732612,0,1494576179,0,1494576179,0,0,0,[],[]⟩
 else ⟨521069329525,-741057225250,-85169381173,0,10957840754,1494576179,10818580024,0,0,[(2,34955066298)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨1041114174140,-323774786142,0,1494576179,0,1494576179,0,0,0,[],[]⟩
 else ⟨524058481883,-669850595654,-82180228815,0,10957840754,1494576179,18283137813,0,0,[(2,33460490119)],[]⟩)
 else (if j < 480 then ⟨-8032802223,-27529059229,0,0,1494576179,1494576179,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-644945761789,-79191076457,0,10957840754,1494576179,1494576179,0,0,[(2,31965913940)],[]⟩
 else ⟨0,-87808286550,0,0,1494576179,1494576179,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-1230830083404,-132172217258,0,0,0,10957840754,0,0,[],[]⟩
 else ⟨-151214384773,-4090587959654,0,151656578177,0,499909122,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-1122730999953,-110256535751,0,0,0,10957840754,0,0,[],[]⟩
 else (if j < 520 then ⟨1029033936207,-960800401834,0,4499182099,0,499909122,0,0,0,[],[]⟩
 else ⟨0,-1014631916503,-94136838246,0,0,0,10957840754,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨1032146717066,-605651493411,0,1494576179,0,1494576179,0,0,0,[],[]⟩
 else ⟨0,-906532833052,-91147685889,0,0,0,10957840754,0,0,[],[]⟩)
 else (if j < 528 then ⟨1071005697718,-376551627524,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-806252062391,-88158533531,0,0,0,10957840754,0,0,[],[]⟩
 else ⟨1044103326497,-243564936187,0,0,0,1494576179,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-718035794516,-85169381173,0,0,0,10957840754,0,0,[],[]⟩
 else ⟨851864223658,-84254505581,0,0,0,1494576179,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-681915681507,-82180228815,0,0,0,10957840754,0,0,[],[]⟩
 else (if j < 540 then ⟨777205927954,-27529059229,0,0,0,1494576179,0,0,0,[],[]⟩
 else ⟨0,-660000000000,-79191076457,0,0,0,10957840754,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,0,1494576179,0,0,0,[],[]⟩
 else ⟨-90801872227,-3922134307290,0,144105014109,0,499909122,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-1133525551114,-110256535751,0,0,0,10957840754,0,0,[],[]⟩
 else (if j < 580 then ⟨946650055074,-708657564898,0,14797167241,1622325937,499909122,0,0,0,[],[]⟩
 else ⟨0,-1025426467663,-94136838246,0,0,0,10957840754,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨1068016545360,-284163944528,0,0,4659660662,0,0,0,0,[],[]⟩
 else ⟨0,-917327384213,-91147685889,0,0,0,10957840754,0,0,[],[]⟩)
 else (if j < 588 then ⟨1041114174140,-212571948230,0,0,10800799137,1494576179,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-809228300762,-88158533531,0,0,0,10957840754,0,0,[],[]⟩
 else ⟨1044103326497,-140979951933,0,0,13847596445,1494576179,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-733831363015,-85169381173,0,0,0,10957840754,0,0,[],[]⟩
 else ⟨1047092478855,-84254505581,0,0,16002424767,1494576179,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-708926529150,-82180228815,0,0,0,10957840754,0,0,[],[]⟩
 else (if j < 600 then ⟨991239019224,-54101220989,0,0,24345854991,1494576179,0,0,0,[],[]⟩
 else ⟨0,-690000000000,-79191076457,0,0,0,10957840754,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-29196387123,0,0,26868146997,1494576179,0,0,0,[],[]⟩
 else ⟨1127724353887,-535931926274,0,8582069500,0,0,0,0,0,[],[⟨1,2,122,21892252815⟩]⟩)
 else (if j < 641 then ⟨0,-1036221018824,-94136838246,0,0,0,10957840754,0,0,[],[]⟩
 else (if j < 644 then ⟨1199370062249,-262980172678,0,0,0,0,0,0,0,[],[⟨1,2,122,21892252815⟩]⟩
 else ⟨0,-928121935373,-91147685889,0,0,0,10957840754,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨1116549483722,-246581077384,0,0,0,0,0,0,0,[],[⟨2,1,286,15181262002⟩]⟩
 else ⟨0,-820022851923,-88158533531,0,0,0,10957840754,0,0,[],[]⟩)
 else (if j < 652 then ⟨1075092012827,-132922202390,0,0,0,1494576179,0,0,0,[],[⟨2,1,286,10329562110⟩]⟩
 else (if j < 653 then ⟨0,-760842210657,-85169381173,0,0,0,10957840754,0,0,[],[]⟩
 else ⟨1066081122140,-102070942716,0,0,0,1494576179,0,0,0,[],[⟨2,1,286,12311704046⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-735937376792,-82180228815,0,0,0,10957840754,0,0,[],[]⟩
 else ⟨974179214809,-71308794222,0,0,0,1125564643,0,0,0,[],[⟨2,1,286,14485777682⟩]⟩)
 else (if j < 661 then ⟨0,-720000000000,-79191076457,0,0,0,10957840754,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-73796036959,0,0,0,499070580,0,0,0,[],[⟨3,1,432,4607476051⟩,⟨2,1,286,10737249707⟩]⟩
 else ⟨1159591091195,-285220813238,0,0,0,0,0,0,0,[],[⟨1,2,156,17265191594⟩,⟨1,1,162,11256889730⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨1162580243553,-228176650590,0,0,0,0,0,0,0,[],[⟨1,2,156,17265191594⟩,⟨1,1,162,11256889730⟩]⟩
 else ⟨1131216452988,-172019689266,0,0,0,0,0,0,0,[],[⟨1,1,162,28610801456⟩]⟩)
 else (if j < 717 then ⟨1104688574070,-162009062763,0,0,19461869252,0,0,0,0,[],[⟨1,1,162,13852285819⟩]⟩
 else (if j < 721 then ⟨945344426016,-254710867948,0,358368250,52079068996,0,0,0,0,[],[]⟩
 else ⟨0,-210615760813,0,0,49477970534,0,0,0,0,[],[]⟩)))
 else (if j < 773 then (if j < 765 then ⟨0,-312796489945,0,0,0,0,0,0,0,[],[]⟩
 else (if j < 769 then ⟨1104815416078,-288064423375,0,0,0,0,0,0,0,[],[⟨1,2,186,34510858602⟩]⟩
 else ⟨1055664382187,-308513755097,0,0,0,0,0,0,0,[],[⟨1,2,186,42260208039⟩]⟩))
 else (if j < 777 then ⟨991736771348,-335115546447,0,0,0,0,0,0,0,[],[⟨1,2,186,50624803439⟩]⟩
 else (if j < 781 then ⟨804579495860,-445772303100,0,6391942637,0,0,0,0,0,[],[⟨1,2,186,56666534719⟩]⟩
 else ⟨0,-392219910036,0,5397275580,0,0,0,0,0,[],[⟨1,2,186,54049541725⟩]⟩))))))))

def p34_sec2 : Book := ⟨34,true,false,10927148527844,-9033537606764,-1939301448496,0,205270154541,-83954847876573,1494576179,1494576179,⟨50,13,9,0,0,0,0,123⟩,p34_sec2Rates⟩
def p34_sec2Root : AcrossRates := ⟨305420817,7984591832,287445305958,-159691836643,-426431937247,588674833675,5,24⟩

theorem p34_sec2_upper : weightedUpper p34_sec2 = -1084661033868 := by decide +kernel

theorem p34_sec2_private : PrivOK p34_sec2 := by
  have a : groups.all (fun p => (p34_sec2.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p34_sec2Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p34_sec2Test0 : p34_sec2Keys0.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p34_sec2Test2 : p34_sec2Keys2.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p34_sec2Test4 : p34_sec2Keys4.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p34_sec2Test6 : p34_sec2Keys6.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p34_sec2Test8 : p34_sec2Keys8.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p34_sec2Test10 : p34_sec2Keys10.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p34_sec2Test12 : p34_sec2Keys12.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p34_sec2Test14 : p34_sec2Keys14.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p34_sec2Test16 : p34_sec2Keys16.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p34_sec2Test18 : p34_sec2Keys18.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p34_sec2Test20 : p34_sec2Keys20.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p34_sec2Test22 : p34_sec2Keys22.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p34_sec2Test24 : p34_sec2Keys24.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p34_sec2Test26 : p34_sec2Keys26.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p34_sec2Test28 : p34_sec2Keys28.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p34_sec2Test30 : p34_sec2Keys30.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p34_sec2Test32 : p34_sec2Keys32.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p34_sec2Test34 : p34_sec2Keys34.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p34_sec2Test36 : p34_sec2Keys36.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p34_sec2Test38 : p34_sec2Keys38.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p34_sec2Test40 : p34_sec2Keys40.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p34_sec2Test42 : p34_sec2Keys42.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p34_sec2Test44 : p34_sec2Keys44.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p34_sec2Test46 : p34_sec2Keys46.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p34_sec2Test48 : p34_sec2Keys48.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p34_sec2Test50 : p34_sec2Keys50.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p34_sec2Test52 : p34_sec2Keys52.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p34_sec2Test54 : p34_sec2Keys54.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p34_sec2Test56 : p34_sec2Keys56.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p34_sec2Test58 : p34_sec2Keys58.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p34_sec2Test60 : p34_sec2Keys60.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p34_sec2Test62 : p34_sec2Keys62.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p34_sec2Test64 : p34_sec2Keys64.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p34_sec2Test66 : p34_sec2Keys66.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p34_sec2Test68 : p34_sec2Keys68.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p34_sec2Test70 : p34_sec2Keys70.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p34_sec2Test72 : p34_sec2Keys72.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p34_sec2Test74 : p34_sec2Keys74.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p34_sec2Test76 : p34_sec2Keys76.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p34_sec2Test78 : p34_sec2Keys78.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p34_sec2Test80 : p34_sec2Keys80.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p34_sec2Test82 : p34_sec2Keys82.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p34_sec2Test84 : p34_sec2Keys84.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p34_sec2Test86 : p34_sec2Keys86.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p34_sec2Test88 : p34_sec2Keys88.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p34_sec2Test90 : p34_sec2Keys90.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p34_sec2Test92 : p34_sec2Keys92.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p34_sec2Test94 : p34_sec2Keys94.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p34_sec2Test96 : p34_sec2Keys96.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p34_sec2Test98 : p34_sec2Keys98.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p34_sec2Test100 : p34_sec2Keys100.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p34_sec2Test102 : p34_sec2Keys102.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p34_sec2Test104 : p34_sec2Keys104.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p34_sec2Test106 : p34_sec2Keys106.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p34_sec2Test108 : p34_sec2Keys108.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p34_sec2Test110 : p34_sec2Keys110.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p34_sec2Test112 : p34_sec2Keys112.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p34_sec2Test114 : p34_sec2Keys114.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p34_sec2Test116 : p34_sec2Keys116.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p34_sec2Test118 : p34_sec2Keys118.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p34_sec2Test120 : p34_sec2Keys120.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p34_sec2Test122 : p34_sec2Keys122.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p34_sec2Test124 : p34_sec2Keys124.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p34_sec2Test126 : p34_sec2Keys126.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p34_sec2Test128 : p34_sec2Keys128.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p34_sec2Test130 : p34_sec2Keys130.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p34_sec2Test132 : p34_sec2Keys132.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p34_sec2Test134 : p34_sec2Keys134.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p34_sec2Test136 : p34_sec2Keys136.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p34_sec2Test138 : p34_sec2Keys138.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p34_sec2Test140 : p34_sec2Keys140.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p34_sec2Test142 : p34_sec2Keys142.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p34_sec2Test144 : p34_sec2Keys144.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p34_sec2Test146 : p34_sec2Keys146.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p34_sec2Test148 : p34_sec2Keys148.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p34_sec2Test150 : p34_sec2Keys150.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p34_sec2Test152 : p34_sec2Keys152.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p34_sec2Test154 : p34_sec2Keys154.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p34_sec2Test156 : p34_sec2Keys156.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p34_sec2Test158 : p34_sec2Keys158.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel
private def p34_sec2Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p34_sec2Test160 : p34_sec2Keys160.all (secTest p34_sec2 p34_sec2Root true 347196860559) = true := by decide +kernel

theorem p34_sec2_checked : SecChecked p34_sec2 p34_sec2Root true 347196860559 := by
  apply sec_of_test
  rw [show groups = p34_sec2Keys0 ++ p34_sec2Keys2 ++ p34_sec2Keys4 ++ p34_sec2Keys6 ++ p34_sec2Keys8 ++ p34_sec2Keys10 ++ p34_sec2Keys12 ++ p34_sec2Keys14 ++ p34_sec2Keys16 ++ p34_sec2Keys18 ++ p34_sec2Keys20 ++ p34_sec2Keys22 ++ p34_sec2Keys24 ++ p34_sec2Keys26 ++ p34_sec2Keys28 ++ p34_sec2Keys30 ++ p34_sec2Keys32 ++ p34_sec2Keys34 ++ p34_sec2Keys36 ++ p34_sec2Keys38 ++ p34_sec2Keys40 ++ p34_sec2Keys42 ++ p34_sec2Keys44 ++ p34_sec2Keys46 ++ p34_sec2Keys48 ++ p34_sec2Keys50 ++ p34_sec2Keys52 ++ p34_sec2Keys54 ++ p34_sec2Keys56 ++ p34_sec2Keys58 ++ p34_sec2Keys60 ++ p34_sec2Keys62 ++ p34_sec2Keys64 ++ p34_sec2Keys66 ++ p34_sec2Keys68 ++ p34_sec2Keys70 ++ p34_sec2Keys72 ++ p34_sec2Keys74 ++ p34_sec2Keys76 ++ p34_sec2Keys78 ++ p34_sec2Keys80 ++ p34_sec2Keys82 ++ p34_sec2Keys84 ++ p34_sec2Keys86 ++ p34_sec2Keys88 ++ p34_sec2Keys90 ++ p34_sec2Keys92 ++ p34_sec2Keys94 ++ p34_sec2Keys96 ++ p34_sec2Keys98 ++ p34_sec2Keys100 ++ p34_sec2Keys102 ++ p34_sec2Keys104 ++ p34_sec2Keys106 ++ p34_sec2Keys108 ++ p34_sec2Keys110 ++ p34_sec2Keys112 ++ p34_sec2Keys114 ++ p34_sec2Keys116 ++ p34_sec2Keys118 ++ p34_sec2Keys120 ++ p34_sec2Keys122 ++ p34_sec2Keys124 ++ p34_sec2Keys126 ++ p34_sec2Keys128 ++ p34_sec2Keys130 ++ p34_sec2Keys132 ++ p34_sec2Keys134 ++ p34_sec2Keys136 ++ p34_sec2Keys138 ++ p34_sec2Keys140 ++ p34_sec2Keys142 ++ p34_sec2Keys144 ++ p34_sec2Keys146 ++ p34_sec2Keys148 ++ p34_sec2Keys150 ++ p34_sec2Keys152 ++ p34_sec2Keys154 ++ p34_sec2Keys156 ++ p34_sec2Keys158 ++ p34_sec2Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p34_sec2Test0, p34_sec2Test2, p34_sec2Test4, p34_sec2Test6, p34_sec2Test8, p34_sec2Test10, p34_sec2Test12, p34_sec2Test14, p34_sec2Test16, p34_sec2Test18, p34_sec2Test20, p34_sec2Test22, p34_sec2Test24, p34_sec2Test26, p34_sec2Test28, p34_sec2Test30, p34_sec2Test32, p34_sec2Test34, p34_sec2Test36, p34_sec2Test38, p34_sec2Test40, p34_sec2Test42, p34_sec2Test44, p34_sec2Test46, p34_sec2Test48, p34_sec2Test50, p34_sec2Test52, p34_sec2Test54, p34_sec2Test56, p34_sec2Test58, p34_sec2Test60, p34_sec2Test62, p34_sec2Test64, p34_sec2Test66, p34_sec2Test68, p34_sec2Test70, p34_sec2Test72, p34_sec2Test74, p34_sec2Test76, p34_sec2Test78, p34_sec2Test80, p34_sec2Test82, p34_sec2Test84, p34_sec2Test86, p34_sec2Test88, p34_sec2Test90, p34_sec2Test92, p34_sec2Test94, p34_sec2Test96, p34_sec2Test98, p34_sec2Test100, p34_sec2Test102, p34_sec2Test104, p34_sec2Test106, p34_sec2Test108, p34_sec2Test110, p34_sec2Test112, p34_sec2Test114, p34_sec2Test116, p34_sec2Test118, p34_sec2Test120, p34_sec2Test122, p34_sec2Test124, p34_sec2Test126, p34_sec2Test128, p34_sec2Test130, p34_sec2Test132, p34_sec2Test134, p34_sec2Test136, p34_sec2Test138, p34_sec2Test140, p34_sec2Test142, p34_sec2Test144, p34_sec2Test146, p34_sec2Test148, p34_sec2Test150, p34_sec2Test152, p34_sec2Test154, p34_sec2Test156, p34_sec2Test158, p34_sec2Test160]

end Erdos151.Order67.Master
