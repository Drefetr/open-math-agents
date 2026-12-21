import order67_lean.master.CleanCheck

/-! Integer prices for H = 38 at 54 ≤ E ≤ 86. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p38_clean54Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-9864140017847,0,1926917568,0,19396279068,0,0,[],[]⟩
 else ⟨0,0,0,10000000000000,5464641217,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-731585429,4926262982,2093186983,0,7019449966,3784118647,2088000000,[(10,1011949566)],[]⟩
 else (if j < 57 then ⟨0,-10000000000000,-9878178917778,0,1926917568,0,20127179277,0,0,[],[]⟩
 else ⟨-520333994669,-10000000000000,0,0,1926917568,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-40740259184,-10000000000000,-16433179518,5092532398,1926917568,0,7019449966,0,0,[(9,1029043365)],[]⟩
 else ⟨-10000000000000,-904621263779,-9873992543812,0,1926917568,0,11462503815,0,0,[],[]⟩)
 else (if j < 62 then ⟨-10000000000000,-528041664939,0,0,1926917568,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨-10000000000000,-223236949200,-11781251187,5092532398,1926917568,0,7243502789,0,2088000000,[(10,787896742)],[]⟩
 else ⟨-32916023581,-10000000000000,-9892217817710,3632773556,1926917568,0,29352618844,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-250125430149,-10000000000000,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-44594094319,-10000000000000,-30472079449,5092532398,1926917568,0,7019449966,858105378,0,[(8,1011949566)],[]⟩)
 else (if j < 117 then ⟨-27732033119,-896866828405,-9888031443743,3466504140,1926917568,0,18547646439,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-510641664939,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-38612010662,-287480538240,-23159840466,4826501333,1926917568,0,7019449966,0,2088000000,[(8,1649907535)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨-10000000000000,-445224354810,-9883845069776,0,1926917568,0,11608865437,0,0,[],[]⟩
 else ⟨-10000000000000,-259174667605,0,0,1926917568,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨-10000000000000,-213744017096,-21168222788,5092532398,1926917568,0,7019449966,0,2088000000,[(8,1302521791)],[]⟩
 else (if j < 169 then ⟨-36769858716,-10000000000000,-9906256717641,3632773556,1926917568,0,32434379722,0,0,[],[]⟩
 else ⟨-160055908643,-10000000000000,0,0,1926917568,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-48447929454,-10000000000000,-44510979381,5092532398,1926917568,0,7019449966,1870054944,0,[(7,1011949566)],[]⟩
 else ⟨-31585868255,-893399731090,-9902070343674,3466504140,1926917568,0,18864364372,0,0,[],[]⟩)
 else (if j < 174 then ⟨-3853835135,-482850860298,0,0,1926917568,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-44594094319,-258615477798,-39859051050,5092532398,1926917568,0,7019449966,57489575257,0,[(7,9581250002)],[]⟩
 else ⟨-26401877793,-476502854611,-9897883969707,3300234724,1926917568,0,19018111889,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-250474667605,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-40740259184,-234012327902,-35207122719,5092532398,1926917568,0,7019449966,15898965251,2088000000,[(7,4263388963)],[]⟩)
 else (if j < 181 then ⟨-10000000000000,-291994477406,-9893697595741,0,1926917568,0,11784499385,0,0,[],[]⟩
 else (if j < 182 then ⟨-10000000000000,-169552335160,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-209890181961,-30555194388,5092532398,1926917568,0,7019449966,0,2088000000,[(7,1851625890)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-40623693851,-10000000000000,-9920295617572,3632773556,1926917568,0,7019449966,0,0,[(9,1011949566)],[]⟩
 else ⟨-115021147889,-10000000000000,0,0,1926917568,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-52301764590,-10000000000000,-58549879312,5092532398,1926917568,0,7019449966,347236966824,0,[(6,58404443285)],[]⟩
 else (if j < 229 then ⟨-35439703390,-881521145879,-9916109243605,3466504140,1926917568,0,19251464067,0,0,[],[]⟩
 else ⟨-7707670270,-447352385388,0,0,1926917568,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-48447929454,-270851837975,-53897950981,5092532398,1926917568,0,7019449966,209946931868,0,[(6,1011949566)],[]⟩
 else ⟨-30255712929,-473001826527,-9911922869639,3300234724,1926917568,0,19422294642,0,0,[],[]⟩)
 else (if j < 234 then ⟨-3853835135,-236579265284,0,0,1926917568,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-44594094319,-258456933177,-49246022650,5092532398,1926917568,0,7019449966,89739036237,0,[(6,16943315766)],[]⟩
 else ⟨-25071722467,-333372726435,-9907736495672,3133965308,1926917568,0,19593125216,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-163752335160,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-40740259184,-233853783281,-44594094319,5092532398,1926917568,0,7019449966,25326015226,2088000000,[(6,6043916221)],[]⟩)
 else (if j < 241 then ⟨-10000000000000,-262270482589,-9903550121705,2967695893,1926917568,0,19913018812,0,0,[],[]⟩
 else (if j < 242 then ⟨-10000000000000,-124741168937,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-210032355796,-40740259184,5092532398,1926917568,0,7019449966,0,0,[(7,1011949566)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-52963226942,-10000000000000,-9936455941992,4693485800,1926917568,0,46577725567,0,0,[],[]⟩
 else ⟨-87731978001,-10000000000000,0,0,1926917568,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-52301764590,-927339699676,-9934996386444,5092532398,1926917568,0,24007393096,0,0,[],[]⟩
 else (if j < 288 then ⟨-11561505405,-404146240206,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-34109548064,-465141734867,-9925961769570,3300234724,1926917568,0,19927523082,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-7707670270,-218830027829,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-28925557602,-329743939128,-9921775395603,3133965308,1926917568,0,20119707479,0,0,[],[]⟩)
 else (if j < 294 then ⟨-18095457305,-144994318833,0,0,1926917568,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-44594094319,-258298388556,-58632994251,5092532398,1926917568,0,8754204795,10000000000000,0,[],[]⟩
 else ⟨-23741567141,-259453046029,-9917589021636,2967695893,1926917568,0,20311891876,0,0,[],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨0,-120391168937,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-40740259184,-233695238661,-54779159115,5092532398,1926917568,0,7128280808,10000000000000,2088000000,[(9,903118723)],[]⟩)
 else (if j < 301 then ⟨-10000000000000,-216211089373,-9913402647670,2801426477,1926917568,0,20671772170,0,0,[],[]⟩
 else (if j < 302 then ⟨-10000000000000,-97854469204,0,0,1926917568,0,0,0,0,[],[]⟩
 else ⟨-10000000000000,-202707343200,-48531044393,4693485800,2325964165,0,7019449966,10000000000000,2088000000,[(9,1011949566)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨14334097274,-10000000000000,-9975776035273,8031399532,0,1926917568,57807743795,0,0,[],[]⟩
 else ⟨4671506196,-10000000000000,0,348000000,0,1926917568,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨18187932409,-1022777015546,-9971922200138,8031399532,0,1926917568,7019449966,0,0,[(4,2470813269007)],[]⟩
 else (if j < 344 then ⟨79655128663,-386003679523,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else ⟨22041767545,-242945775248,-9968068365002,8031399532,0,1926917568,41493019237,0,0,[(4,2469849810223)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨83508963799,-168760482391,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else ⟨25895602680,-297435595495,-9964214529867,8031399532,0,1926917568,26014750719,0,0,[(4,2468886351439)],[]⟩)
 else (if j < 352 then ⟨87362798934,-93776859923,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else (if j < 353 then ⟨29749437815,-222380962121,-9960360694732,8031399532,0,1926917568,27209354557,0,0,[(4,2467922892655)],[]⟩
 else ⟨91216634069,-53687347529,0,348000000,0,1926917568,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨33603272950,-212098555557,-9956506859597,8031399532,0,1926917568,11793047892,0,0,[(4,2466959433872)],[]⟩
 else ⟨95070469204,-28092106039,0,348000000,0,1926917568,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨-10000000000000,-95256728201,-9925001921363,3422882349,1202452255,1926917568,13278660811,0,0,[],[]⟩
 else (if j < 392 then ⟨-10000000000000,-9744000000,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else ⟨10480262139,-10000000000000,-9989814935204,8031399532,0,0,72181261066,0,0,[(3,3292458447253)],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-185651454862,-10000000000000,0,32547864157,0,1926917568,0,0,0,[],[]⟩
 else (if j < 397 then ⟨14334097274,-909730122075,-9985961100069,8031399532,0,1926917568,26502519608,0,0,[(3,3293743058965)],[]⟩
 else ⟨75801293528,-417730723995,0,348000000,0,1926917568,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨18187932409,-249374346677,-9982107264934,8031399532,0,1926917568,55095002463,0,0,[(3,3292458447253)],[]⟩
 else (if j < 404 then ⟨79655128663,-188477839762,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else ⟨22041767545,-323629248617,-9978253429799,8031399532,0,1926917568,28010725851,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨83508963799,-109490988260,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else ⟨25895602680,-228809533549,-9974399594663,8031399532,0,1926917568,33347663406,0,0,[(3,3289889223830)],[]⟩)
 else (if j < 412 then ⟨87362798934,-68070644942,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else (if j < 413 then ⟨29749437815,-218527126986,-9970545759528,8031399532,0,1926917568,20108524018,0,0,[(3,3288604612118)],[]⟩
 else ⟨91216634069,-41140278023,0,348000000,0,1926917568,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨61800373171,-123653419760,-9945544099228,4506762004,861119734,1926917568,15659849941,0,0,[(3,3292647035993)],[]⟩
 else ⟨95070469204,-21902088366,0,348000000,0,1926917568,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨-10000000000000,-89474167843,-9934854447327,3256612933,1634752735,1926917568,11838398693,0,0,[(3,3292537148976)],[]⟩
 else (if j < 452 then ⟨-10000000000000,-7059428571,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else ⟨10480262139,-1178636951183,-10000000000000,8031399532,0,1926917568,7019449966,0,0,[(2,4939602638881)],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨71947458393,-441750098196,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else ⟨14334097274,-255802918105,-9996146164865,8031399532,0,1926917568,78757774673,0,0,[(2,4937675721314)],[]⟩)
 else (if j < 460 then ⟨75801293528,-204341361997,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else (if j < 461 then ⟨18187932409,-245520511542,-9992292329730,8031399532,0,1926917568,60526651014,0,0,[(2,4935748803746)],[]⟩
 else ⟨79655128663,-122635893174,0,348000000,0,1926917568,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨22041767545,-235238104978,-9988438494595,8031399532,0,1926917568,43447084923,0,0,[(2,4933821886178)],[]⟩
 else ⟨83508963799,-79856241195,0,348000000,0,1926917568,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨25895602680,-224955698414,-9984584659459,8031399532,0,1926917568,27653233117,0,0,[(2,4931894968611)],[]⟩
 else (if j < 472 then ⟨87362798934,-52646915954,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else ⟨44423646090,-170650667025,-9969725168118,6197123497,1834276034,1926917568,25117160705,0,0,[(2,4928133775009)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨91216634069,-32775565019,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else ⟨69673317220,-112739531686,-9955173414985,3522643998,4508755534,1926917568,24164031570,0,0,[(2,4926206857441)],[]⟩)
 else (if j < 480 then ⟨95070469204,-17480647170,0,348000000,0,1926917568,0,0,0,[],[]⟩
 else (if j < 481 then ⟨-10000000000000,-97060693945,-9951319579850,2959747108,5071652424,1926917568,17778966939,0,0,[(2,4925405733654)],[]⟩
 else ⟨-10000000000000,0,0,0,348000000,1926917568,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨-74436953914,-511297042830,0,18646051538,0,1560533876,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 520 then ⟨75279094269,-124419335457,0,413274907,0,1610414701,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨82439128663,-75785131525,0,0,0,1527759719,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 528 then ⟨78309806835,-51652067386,0,0,0,1926917568,0,0,0,[],[]⟩
 else (if j < 529 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨82163641970,-34544851480,0,0,0,1926917568,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨86017477106,-20841010884,0,0,0,1926917568,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 540 then ⟨89871312241,-9599671654,0,0,0,1926917568,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨-10000000000000,0,0,0,0,1926917568,0,0,0,[],[]⟩
 else ⟨-213478600066,-923728495484,0,36026257307,0,973848151,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 580 then ⟨37666102174,-168764422855,0,5114898919,0,1023728976,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨82439128663,-47730443016,0,0,0,1018506480,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 588 then ⟨86292963799,-30625309331,0,0,0,1018506480,0,0,0,[],[]⟩
 else (if j < 589 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨71978577174,-23016273499,0,0,0,1926917568,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨67304620092,-11607670270,0,0,0,1926917568,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 600 then ⟨79686247445,-5803835135,0,0,101850649,1926917568,0,0,0,[],[]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨-10000000000000,0,0,0,975000000,1926917568,0,0,0,[],[]⟩
 else ⟨91053883993,-50382461378,0,0,0,128554856,0,0,0,[],[⟨1,2,122,2078098411⟩]⟩)
 else (if j < 641 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 644 then ⟨87006143882,-32422173663,0,0,0,486924076,0,0,0,[],[⟨1,2,122,761169203⟩]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨90182450720,-19325853619,0,0,0,509253240,0,0,0,[],[⟨1,2,122,648247820⟩]⟩
 else ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩)
 else (if j < 652 then ⟨67710181593,-17478174620,0,0,0,1926917568,0,0,0,[],[⟨1,2,122,986111536⟩]⟩
 else (if j < 653 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨73386934988,-11502811601,0,0,0,1926917568,0,0,0,[],[⟨1,2,122,1289931246⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else ⟨76332409252,-4919799898,0,0,0,1926917568,0,0,0,[],[⟨1,2,122,1138537767⟩]⟩)
 else (if j < 661 then ⟨-10000000000000,-10000000000000,-10000000000000,0,0,0,10000000000000,0,0,[],[]⟩
 else (if j < 701 then ⟨-10000000000000,1422857143,0,0,0,1926917568,0,0,0,[],[⟨1,2,122,797142857⟩]⟩
 else ⟨100363156867,-58862375680,0,141775273,0,0,0,0,0,[],[⟨1,2,156,5163604194⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨108671118911,-49523389033,0,0,0,79272310,0,0,0,[],[⟨1,2,156,6111151319⟩]⟩
 else ⟨102527646192,-37142541775,0,0,0,0,0,0,0,[],[⟨1,1,162,6190423629⟩]⟩)
 else (if j < 717 then ⟨59406728861,-15596562557,0,0,0,1926917568,0,0,0,[],[⟨1,1,162,1972223072⟩]⟩
 else (if j < 721 then ⟨62805453969,-9792932939,0,0,0,1926917568,0,0,0,[],[⟨1,1,162,1744668058⟩]⟩
 else ⟨-10000000000000,-4058823529,0,0,0,1926917568,0,0,0,[],[⟨1,1,162,1482352941⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨80639828018,-70754677915,0,0,0,79272310,0,0,0,[],[⟨1,2,186,6996195481⟩]⟩
 else (if j < 769 then ⟨81334656045,-78740562704,0,0,0,0,0,0,0,[],[⟨1,2,186,9289149829⟩]⟩
 else ⟨87654101413,-59533594776,0,0,0,0,0,0,0,[],[⟨1,2,186,8056344713⟩]⟩))
 else (if j < 777 then ⟨76809280958,-35846830722,0,0,0,0,0,0,0,[],[⟨1,2,186,6479896968⟩]⟩
 else (if j < 781 then ⟨97076107205,-18022968407,0,0,0,0,0,0,0,[],[⟨1,2,186,4703351398⟩]⟩
 else ⟨-10000000000000,-17914285714,0,0,0,1926917568,0,0,0,[],[⟨1,2,186,3214285714⟩]⟩))))))))

def p38_clean54 : Book := ⟨38,true,false,66922437838,-830625464939,75127762366,-9868655721923,36874042539,9999999999984,1926917568,348000000,⟨79,20,8,1,0,0,0,0⟩,p38_clean54Rates⟩
def p38_clean54Root : AcrossRates := ⟨0,670783593,0,5366268740,-9973996567966,9988753807002,1,86⟩

theorem p38_clean54_upper : weightedUpper p38_clean54 = -78114126672 := by decide +kernel

theorem p38_clean54_private : PrivOK p38_clean54 := by
  have a : groups.all (fun p => (p38_clean54.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p38_clean54Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p38_clean54Test0 : p38_clean54Keys0.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p38_clean54Test2 : p38_clean54Keys2.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p38_clean54Test4 : p38_clean54Keys4.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p38_clean54Test6 : p38_clean54Keys6.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p38_clean54Test8 : p38_clean54Keys8.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p38_clean54Test10 : p38_clean54Keys10.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p38_clean54Test12 : p38_clean54Keys12.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p38_clean54Test14 : p38_clean54Keys14.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p38_clean54Test16 : p38_clean54Keys16.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p38_clean54Test18 : p38_clean54Keys18.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p38_clean54Test20 : p38_clean54Keys20.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p38_clean54Test22 : p38_clean54Keys22.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p38_clean54Test24 : p38_clean54Keys24.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p38_clean54Test26 : p38_clean54Keys26.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p38_clean54Test28 : p38_clean54Keys28.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p38_clean54Test30 : p38_clean54Keys30.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p38_clean54Test32 : p38_clean54Keys32.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p38_clean54Test34 : p38_clean54Keys34.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p38_clean54Test36 : p38_clean54Keys36.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p38_clean54Test38 : p38_clean54Keys38.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p38_clean54Test40 : p38_clean54Keys40.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p38_clean54Test42 : p38_clean54Keys42.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p38_clean54Test44 : p38_clean54Keys44.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p38_clean54Test46 : p38_clean54Keys46.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p38_clean54Test48 : p38_clean54Keys48.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p38_clean54Test50 : p38_clean54Keys50.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p38_clean54Test52 : p38_clean54Keys52.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p38_clean54Test54 : p38_clean54Keys54.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p38_clean54Test56 : p38_clean54Keys56.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p38_clean54Test58 : p38_clean54Keys58.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p38_clean54Test60 : p38_clean54Keys60.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p38_clean54Test62 : p38_clean54Keys62.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p38_clean54Test64 : p38_clean54Keys64.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p38_clean54Test66 : p38_clean54Keys66.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p38_clean54Test68 : p38_clean54Keys68.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p38_clean54Test70 : p38_clean54Keys70.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p38_clean54Test72 : p38_clean54Keys72.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p38_clean54Test74 : p38_clean54Keys74.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p38_clean54Test76 : p38_clean54Keys76.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p38_clean54Test78 : p38_clean54Keys78.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p38_clean54Test80 : p38_clean54Keys80.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p38_clean54Test82 : p38_clean54Keys82.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p38_clean54Test84 : p38_clean54Keys84.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p38_clean54Test86 : p38_clean54Keys86.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p38_clean54Test88 : p38_clean54Keys88.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p38_clean54Test90 : p38_clean54Keys90.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p38_clean54Test92 : p38_clean54Keys92.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p38_clean54Test94 : p38_clean54Keys94.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p38_clean54Test96 : p38_clean54Keys96.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p38_clean54Test98 : p38_clean54Keys98.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p38_clean54Test100 : p38_clean54Keys100.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p38_clean54Test102 : p38_clean54Keys102.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p38_clean54Test104 : p38_clean54Keys104.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p38_clean54Test106 : p38_clean54Keys106.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p38_clean54Test108 : p38_clean54Keys108.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p38_clean54Test110 : p38_clean54Keys110.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p38_clean54Test112 : p38_clean54Keys112.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p38_clean54Test114 : p38_clean54Keys114.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p38_clean54Test116 : p38_clean54Keys116.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p38_clean54Test118 : p38_clean54Keys118.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p38_clean54Test120 : p38_clean54Keys120.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p38_clean54Test122 : p38_clean54Keys122.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p38_clean54Test124 : p38_clean54Keys124.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p38_clean54Test126 : p38_clean54Keys126.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p38_clean54Test128 : p38_clean54Keys128.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p38_clean54Test130 : p38_clean54Keys130.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p38_clean54Test132 : p38_clean54Keys132.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p38_clean54Test134 : p38_clean54Keys134.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p38_clean54Test136 : p38_clean54Keys136.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p38_clean54Test138 : p38_clean54Keys138.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p38_clean54Test140 : p38_clean54Keys140.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p38_clean54Test142 : p38_clean54Keys142.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p38_clean54Test144 : p38_clean54Keys144.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p38_clean54Test146 : p38_clean54Keys146.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p38_clean54Test148 : p38_clean54Keys148.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p38_clean54Test150 : p38_clean54Keys150.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p38_clean54Test152 : p38_clean54Keys152.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p38_clean54Test154 : p38_clean54Keys154.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p38_clean54Test156 : p38_clean54Keys156.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p38_clean54Test158 : p38_clean54Keys158.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel
private def p38_clean54Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p38_clean54Test160 : p38_clean54Keys160.all (cleanTest p38_clean54 p38_clean54Root) = true := by decide +kernel

theorem p38_clean54_checked : CleanChecked p38_clean54 p38_clean54Root := by
  apply clean_of_test
  rw [show groups = p38_clean54Keys0 ++ p38_clean54Keys2 ++ p38_clean54Keys4 ++ p38_clean54Keys6 ++ p38_clean54Keys8 ++ p38_clean54Keys10 ++ p38_clean54Keys12 ++ p38_clean54Keys14 ++ p38_clean54Keys16 ++ p38_clean54Keys18 ++ p38_clean54Keys20 ++ p38_clean54Keys22 ++ p38_clean54Keys24 ++ p38_clean54Keys26 ++ p38_clean54Keys28 ++ p38_clean54Keys30 ++ p38_clean54Keys32 ++ p38_clean54Keys34 ++ p38_clean54Keys36 ++ p38_clean54Keys38 ++ p38_clean54Keys40 ++ p38_clean54Keys42 ++ p38_clean54Keys44 ++ p38_clean54Keys46 ++ p38_clean54Keys48 ++ p38_clean54Keys50 ++ p38_clean54Keys52 ++ p38_clean54Keys54 ++ p38_clean54Keys56 ++ p38_clean54Keys58 ++ p38_clean54Keys60 ++ p38_clean54Keys62 ++ p38_clean54Keys64 ++ p38_clean54Keys66 ++ p38_clean54Keys68 ++ p38_clean54Keys70 ++ p38_clean54Keys72 ++ p38_clean54Keys74 ++ p38_clean54Keys76 ++ p38_clean54Keys78 ++ p38_clean54Keys80 ++ p38_clean54Keys82 ++ p38_clean54Keys84 ++ p38_clean54Keys86 ++ p38_clean54Keys88 ++ p38_clean54Keys90 ++ p38_clean54Keys92 ++ p38_clean54Keys94 ++ p38_clean54Keys96 ++ p38_clean54Keys98 ++ p38_clean54Keys100 ++ p38_clean54Keys102 ++ p38_clean54Keys104 ++ p38_clean54Keys106 ++ p38_clean54Keys108 ++ p38_clean54Keys110 ++ p38_clean54Keys112 ++ p38_clean54Keys114 ++ p38_clean54Keys116 ++ p38_clean54Keys118 ++ p38_clean54Keys120 ++ p38_clean54Keys122 ++ p38_clean54Keys124 ++ p38_clean54Keys126 ++ p38_clean54Keys128 ++ p38_clean54Keys130 ++ p38_clean54Keys132 ++ p38_clean54Keys134 ++ p38_clean54Keys136 ++ p38_clean54Keys138 ++ p38_clean54Keys140 ++ p38_clean54Keys142 ++ p38_clean54Keys144 ++ p38_clean54Keys146 ++ p38_clean54Keys148 ++ p38_clean54Keys150 ++ p38_clean54Keys152 ++ p38_clean54Keys154 ++ p38_clean54Keys156 ++ p38_clean54Keys158 ++ p38_clean54Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p38_clean54Test0, p38_clean54Test2, p38_clean54Test4, p38_clean54Test6, p38_clean54Test8, p38_clean54Test10, p38_clean54Test12, p38_clean54Test14, p38_clean54Test16, p38_clean54Test18, p38_clean54Test20, p38_clean54Test22, p38_clean54Test24, p38_clean54Test26, p38_clean54Test28, p38_clean54Test30, p38_clean54Test32, p38_clean54Test34, p38_clean54Test36, p38_clean54Test38, p38_clean54Test40, p38_clean54Test42, p38_clean54Test44, p38_clean54Test46, p38_clean54Test48, p38_clean54Test50, p38_clean54Test52, p38_clean54Test54, p38_clean54Test56, p38_clean54Test58, p38_clean54Test60, p38_clean54Test62, p38_clean54Test64, p38_clean54Test66, p38_clean54Test68, p38_clean54Test70, p38_clean54Test72, p38_clean54Test74, p38_clean54Test76, p38_clean54Test78, p38_clean54Test80, p38_clean54Test82, p38_clean54Test84, p38_clean54Test86, p38_clean54Test88, p38_clean54Test90, p38_clean54Test92, p38_clean54Test94, p38_clean54Test96, p38_clean54Test98, p38_clean54Test100, p38_clean54Test102, p38_clean54Test104, p38_clean54Test106, p38_clean54Test108, p38_clean54Test110, p38_clean54Test112, p38_clean54Test114, p38_clean54Test116, p38_clean54Test118, p38_clean54Test120, p38_clean54Test122, p38_clean54Test124, p38_clean54Test126, p38_clean54Test128, p38_clean54Test130, p38_clean54Test132, p38_clean54Test134, p38_clean54Test136, p38_clean54Test138, p38_clean54Test140, p38_clean54Test142, p38_clean54Test144, p38_clean54Test146, p38_clean54Test148, p38_clean54Test150, p38_clean54Test152, p38_clean54Test154, p38_clean54Test156, p38_clean54Test158, p38_clean54Test160]

end Erdos151.Order67.Master
