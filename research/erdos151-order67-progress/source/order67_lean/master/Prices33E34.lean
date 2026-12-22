import order67_lean.master.AcrossCheck

/-! Integer prices for H = 33 at 34 ≤ E ≤ 80. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_e34Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,175631210,0,292718684,0,0,[(2,390042352)],[]⟩
 else ⟨0,0,0,0,1654163106,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,117087474,175631210,0,292718684,117087474,250901729,[(10,390042352)],[]⟩
 else (if j < 57 then ⟨-187397886,0,-702380021,81859857,175631210,0,329365332,0,0,[(9,353395704)],[]⟩
 else ⟨-177766210178,0,0,0,175631210,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-469218818,0,-585437368,117087474,175631210,0,292718684,507129826,0,[(9,390042352)],[]⟩
 else ⟨0,-14778724422,-70020771,35010386,175631210,0,292718684,0,0,[(4,390042352)],[]⟩)
 else (if j < 62 then ⟨0,-178468735020,0,0,175631210,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-16420266181,-234174947,117087474,175631210,0,292718684,0,250901729,[(9,390042352)],[]⟩
 else ⟨-1042925715,0,-1640093553,117087474,175631210,0,351759550,0,0,[(7,331001486)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-80183105089,0,0,0,175631210,0,0,0,0,[],[]⟩
 else ⟨-1042925715,0,-1170874735,117087474,175631210,0,393134736,93843764,0,[(8,289626300)],[]⟩)
 else (if j < 117 then ⟨-222444477,-17604234894,-784420903,76030827,175631210,0,355515620,0,0,[(9,327245416)],[]⟩
 else (if j < 118 then ⟨-222444477,-160846290543,0,76030827,175631210,0,0,0,0,[],[]⟩
 else ⟨-550897649,-18507481119,-819612315,117087474,175631210,0,292718684,390042352,250901729,[(8,390042352)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-14549424041,-140041542,35010386,175631210,0,292718684,0,0,[(2,390042352)],[]⟩
 else ⟨0,-80885629930,0,0,175631210,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-16069003761,-468349894,117087474,175631210,0,292718684,0,250901729,[(8,404678286)],[]⟩
 else (if j < 169 then ⟨-1616632612,0,-2225530921,117087474,175631210,0,426606753,0,0,[(6,256154283)],[]⟩
 else ⟨-47655403393,0,0,0,175631210,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-1616632612,0,-1756312103,117087474,175631210,0,774233935,93843764,0,[(7,219560814)],[]⟩
 else ⟨-1124604546,-21297220897,-1780424737,117087474,175631210,0,357725743,0,0,[(6,325035293)],[]⟩)
 else (if j < 174 then ⟨-514620083,-142639494853,0,40839416,175631210,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-1124604546,-21297220897,-1405049682,117087474,175631210,0,537829980,0,0,[(7,278601680)],[]⟩
 else ⟨-280662367,-17475199719,-866099735,70165592,175631210,0,292718684,0,0,[(6,116870243),(7,273172110)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨-140041542,-72115609159,0,0,175631210,0,0,0,0,[],[]⟩
 else ⟨-656037421,-18507481119,-1053787262,117087474,175631210,0,292718684,2578808541,250901729,[(7,719450018)],[]⟩)
 else (if j < 181 then ⟨0,-14555836730,-210062313,35010386,175631210,0,292718684,0,168824641,[(8,390042352)],[]⟩
 else (if j < 182 then ⟨0,-48357928234,0,0,175631210,0,0,0,0,[],[]⟩
 else ⟨0,-15717741340,-702524841,117087474,175631210,0,292718684,0,250901729,[(7,423495916)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-2190339509,0,-2810968288,117087474,175631210,0,493550787,0,0,[(4,189210249)],[]⟩
 else ⟨-31391552545,0,0,0,175631210,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-2190339509,0,-2341749471,117087474,175631210,0,1161417430,93843764,0,[(9,84093444)],[]⟩
 else (if j < 229 then ⟨-1710041914,-23311846180,-2365862104,117087474,175631210,0,448735625,0,0,[(5,234025411)],[]⟩
 else ⟨-1006286097,-123249876727,0,29117996,175631210,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-1710041914,-23311846180,-1990487050,117087474,175631210,0,806566856,0,0,[(7,167161008)],[]⟩
 else ⟨-678412207,-19748798798,-1216927693,46704651,175631210,0,355041737,0,0,[(6,327719299)],[]⟩)
 else (if j < 234 then ⟨-655023677,-62830606254,0,0,175631210,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-1241474789,-21297220897,-1639224629,117087474,175631210,0,292718684,10198146692,250901729,[(6,1979233929)],[]⟩
 else ⟨-420993550,-17475199719,-1006430918,70165592,175631210,0,308323106,0,0,[(6,374437930)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨-303761256,-42456674482,0,0,175631210,0,0,0,0,[],[]⟩
 else ⟨-772907664,-18507481119,-1287962209,117087474,175631210,0,292718684,2953531903,250901729,[(6,856319768)],[]⟩)
 else (if j < 241 then ⟨0,-14974406982,-515601692,64450211,175631210,0,651949808,0,0,[(6,438660842)],[]⟩
 else (if j < 242 then ⟨0,-32094077386,0,0,175631210,0,0,0,0,[],[]⟩
 else ⟨0,-15717741340,-936699788,117087474,175631210,0,300701921,0,250901729,[(6,448586089)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-2633936416,0,-3233768168,100823725,175631210,0,664176340,0,0,[(4,18584696)],[]⟩
 else ⟨-21633242036,0,0,0,175631210,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-2295479282,-26198588583,-2951299472,117087474,175631210,0,585250448,0,0,[(4,97510588)],[]⟩
 else (if j < 288 then ⟨-1521268232,-102783662091,0,0,175631210,0,0,0,0,[],[]⟩
 else ⟨-1207717102,-21548104779,-1732199469,39688092,199092151,0,365829860,0,0,[(4,316931176)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-1170005812,-53030621213,0,0,175631210,0,0,0,0,[],[]⟩
 else ⟨-818743391,-19901294914,-1392450288,40839416,246014033,0,334774593,0,245036494,[(5,347986443)],[]⟩)
 else (if j < 294 then ⟨-818743391,-36212099307,0,0,175631210,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-1358345032,-21297220897,-1873399576,117087474,175631210,0,440724592,1016062434,250901729,[(10,242036444)],[]⟩
 else ⟨-514402852,-17451738779,-1052918338,58435121,234283563,0,292718684,0,250901729,[(5,390042352)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-467480970,-27627207143,0,0,175631210,0,0,0,0,[],[]⟩
 else ⟨-936699788,-18507481119,-1522137156,117087474,175631210,0,292718684,1988991692,250901729,[(10,390042352)],[]⟩)
 else (if j < 301 then ⟨0,-15154678759,-701655917,70165592,222553092,0,292718684,0,250901729,[(5,435276902)],[]⟩
 else (if j < 302 then ⟨0,-22335766877,0,0,175631210,0,0,0,0,[],[]⟩
 else ⟨0,-15717741340,-1170874735,117087474,175631210,0,292718684,1481861867,250901729,[(10,390042352)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨3955304268,0,-12103389581,682761036,0,175631210,682761036,0,0,[],[]⟩
 else ⟨-9848563083,0,0,41816955,0,175631210,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨5016308464,-22101449715,-9709772093,605773785,76987251,175631210,682761036,0,0,[],[]⟩
 else (if j < 344 then ⟨8808421837,-103945470759,0,41816955,0,175631210,0,0,0,[],[]⟩
 else ⟨5299041361,-19610364749,-9467632518,626070445,56690591,175631210,638275759,0,0,[(9,44485277)],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨9159684258,-48677040839,0,41816955,0,175631210,0,0,0,[],[]⟩
 else ⟨8069582323,-12304665796,-6115732861,335391098,347369938,175631210,682761036,0,0,[],[]⟩)
 else (if j < 352 then ⟨9510946678,-30020055919,0,41816955,0,175631210,0,0,0,[],[]⟩
 else (if j < 353 then ⟨8873412618,-9630531116,-5311902566,290550584,392210452,175631210,863243667,0,0,[(4,631955099)],[]⟩
 else ⟨9862209099,-20515932248,0,41816955,0,175631210,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨9641039432,-7046905139,-4540387522,250235506,394980497,175631210,683272919,0,0,[],[]⟩
 else ⟨10213471519,-14672953077,0,41816955,0,175631210,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-4786532719,-4110485835,193670920,482584616,175631210,639024240,0,0,[(5,43736796)],[]⟩
 else (if j < 392 then ⟨0,-10660546157,0,41816955,0,175631210,0,0,0,[],[]⟩
 else ⟨6179966265,0,-14171436494,682761036,0,0,3377962749,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨-5983286049,0,0,41816955,0,175631210,0,0,0,[],[]⟩
 else (if j < 397 then ⟨5854984312,-21195373080,-8515067940,427759632,255001404,175631210,646191795,0,0,[(10,36569241)],[]⟩
 else ⟨8253113788,-95833080860,0,127993448,0,175631210,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨5720369492,-19592140678,-8794613011,500224758,182536278,175631210,682761036,0,0,[],[]⟩
 else (if j < 404 then ⟨8738401066,-44001932269,0,60981020,0,175631210,0,0,0,[],[]⟩
 else ⟨7201312771,-14155706172,-7054710459,370745121,312015915,175631210,1301328355,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨9089663486,-26892535170,0,41816955,0,175631210,0,0,0,[],[]⟩
 else ⟨8241053369,-11407749475,-5920800874,296415820,386345216,175631210,882119111,0,0,[(3,566937936)],[]⟩)
 else (if j < 412 then ⟨9440925907,-18363428090,0,41816955,0,175631210,0,0,0,[],[]⟩
 else (if j < 413 then ⟨9028966806,-8574746677,-5047185623,253564913,398075687,175631210,671856706,0,0,[(3,10904330)],[]⟩
 else ⟨9792188328,-13105458873,0,41816955,0,175631210,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨9650793757,-6570162211,-4695923203,231474817,448033469,175631210,643435514,0,0,[(3,648933725)],[]⟩
 else ⟨10143450748,-9483058589,0,41816955,0,175631210,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-4253625183,-4377188280,178837555,503923481,175631210,613894264,0,0,[(8,268691816)],[]⟩
 else (if j < 452 then ⟨0,-6795269122,0,41816955,0,175631210,0,0,0,[],[]⟩
 else ⟨6992323896,-27095222160,-12385561771,563674934,119086102,0,3229545425,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨11167187731,-84688752663,0,41816955,0,0,0,0,0,[],[]⟩
 else ⟨8314471422,-21485893307,-9748423147,454044766,228716270,0,1797532669,0,0,[],[]⟩)
 else (if j < 460 then ⟨11612293915,-38150830135,0,41816955,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨7163587935,-15300888909,-7021727249,302281055,380479981,175631210,1488936616,0,0,[],[]⟩
 else ⟨8526510987,-25229881918,0,131915673,0,175631210,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨7702537883,-12681720234,-6459316360,290550584,392210452,175631210,888950855,0,0,[(2,472095023)],[]⟩
 else ⟨9019642715,-16000282335,0,41816955,0,175631210,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨9322184801,-9920367930,-5632622991,234773034,447988002,130111190,292718684,0,0,[(2,390042352)],[]⟩
 else (if j < 472 then ⟨9370905136,-11369451392,0,41816955,0,175631210,0,0,0,[],[]⟩
 else ⟨8888635623,-8410206874,-5281360570,253564913,429196123,175631210,292718684,0,0,[(2,361913781),(9,28128572)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨9722167556,-8165143290,0,41816955,0,175631210,0,0,0,[],[]⟩
 else ⟨9837716906,-5619147255,-4930098150,178837555,503923481,175631210,292718684,0,0,[(2,668461165)],[]⟩)
 else (if j < 480 then ⟨-14828392046,-2218587951,0,41816955,0,175631210,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-2937002014,-4578835729,68584567,614176469,175631210,292718684,0,0,[(2,713335931)],[]⟩
 else ⟨0,-3896311347,0,41816955,0,175631210,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-13590891342,-7271847620,0,0,0,682761036,0,0,[],[]⟩
 else ⟨-10756597612,-79944860736,0,2764748725,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-10722478051,-6920585200,0,0,0,682761036,0,0,[],[]⟩
 else (if j < 520 then ⟨11806498370,-19102322660,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-8247425024,-6569322779,0,0,0,682761036,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨12251604554,-11958864691,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-6044499561,-6218060359,0,0,0,682761036,0,0,[],[]⟩)
 else (if j < 528 then ⟨8949621944,-8712225448,0,0,0,175631210,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-4552387555,-5866797938,0,0,0,682761036,0,0,[],[]⟩
 else ⟨6727149224,-4792678368,0,0,0,175631210,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-2775063151,-5515535517,0,0,0,682761036,0,0,[],[]⟩
 else ⟨7324188644,-3433568985,0,0,0,175631210,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-1526019275,-5164273097,0,0,0,682761036,0,0,[],[]⟩
 else (if j < 540 then ⟨6501176132,-2087470602,0,0,0,175631210,0,0,0,[],[]⟩
 else ⟨0,-283809393,-4813010676,0,0,0,682761036,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-1223396862,0,0,0,175631210,0,0,0,[],[]⟩
 else ⟨-6973382439,-68198089265,0,2274305430,79444000,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-10700997067,-7154760147,0,0,0,682761036,0,0,[],[]⟩
 else (if j < 580 then ⟨11666167187,-10636554114,0,0,189074168,0,0,0,0,[],[]⟩
 else ⟨0,-8225944040,-6803497726,0,0,0,682761036,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨9513263808,-8161501087,0,0,415687569,134592666,0,0,0,[],[]⟩
 else ⟨0,-5750891012,-6452235306,0,0,0,682761036,0,0,[],[]⟩)
 else (if j < 588 then ⟨10415446684,-5686448059,0,0,426220508,107046644,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-4204235462,-6100972885,0,0,0,682761036,0,0,[],[]⟩
 else ⟨9208518274,-5709851963,0,46624874,570022991,175631210,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-2737456833,-5749710465,0,0,0,682761036,0,0,[],[]⟩
 else ⟨9582126014,-3791244095,0,0,620681969,175631210,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-1378347451,-5398448044,0,0,0,682761036,0,0,[],[]⟩
 else (if j < 600 then ⟨9933388435,-2688201089,0,21338865,533077850,175631210,0,0,0,[],[]⟩
 else ⟨0,-19238068,-5047185623,0,0,0,682761036,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-1220281621,0,6190083,445473731,175631210,0,0,0,[],[]⟩
 else ⟨13793639146,-14465844399,0,168873696,0,0,0,0,0,[],[⟨1,2,122,603132119⟩]⟩)
 else (if j < 641 then ⟨0,-8204463055,-7037672673,0,0,0,682761036,0,0,[],[]⟩
 else (if j < 644 then ⟨13300594888,-9768351413,0,0,690256365,0,0,0,0,[],[⟨1,2,122,286578776⟩]⟩
 else ⟨0,-5729410028,-6686410253,0,0,0,682761036,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨13602714463,-6829385893,0,0,0,0,0,0,0,[],[⟨2,1,286,426836618⟩]⟩
 else ⟨0,-4102978905,-6335147832,0,0,0,682761036,0,0,[],[]⟩)
 else (if j < 652 then ⟨10177905862,-5122039420,0,0,0,175631210,0,0,0,[],[⟨2,1,286,339021013⟩]⟩
 else (if j < 653 then ⟨0,-2743869523,-5983885412,0,0,0,682761036,0,0,[],[]⟩
 else ⟨13779594237,-3481187624,0,0,0,26237979,0,0,0,[],[⟨2,1,286,426541453⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-1384760140,-5632622991,0,0,0,682761036,0,0,[],[]⟩
 else ⟨9714961415,-715556926,0,0,0,48623091,0,0,0,[],[⟨2,1,286,309155372⟩]⟩)
 else (if j < 661 then ⟨0,-25650757,-5281360570,0,0,0,682761036,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-1353880771,0,1555164,0,175631210,0,0,0,[],[⟨2,1,286,285212397⟩]⟩
 else ⟨12939687414,-10237570231,0,0,28545780,0,0,0,0,[],[⟨1,1,162,995211243⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨13619403007,-7814681130,0,0,20455866,0,0,0,0,[],[⟨1,1,162,956379276⟩]⟩
 else ⟨14299118600,-5731959603,0,0,0,0,0,0,0,[],[⟨1,1,162,929913259⟩]⟩)
 else (if j < 717 then ⟨11583697745,-6074623322,0,0,1203500347,0,0,0,0,[],[]⟩
 else (if j < 721 then ⟨12581863730,-5614831102,0,0,1212301267,30477500,0,0,0,[],[⟨1,1,162,24798405⟩]⟩
 else ⟨0,-4213764051,0,0,1145820188,10740492,0,0,0,[],[⟨1,1,162,80965833⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨11445342517,-12595851420,0,0,0,0,0,0,0,[],[⟨1,2,186,1259585142⟩]⟩
 else (if j < 769 then ⟨11758814435,-10783368445,0,0,0,0,0,0,0,[],[⟨1,2,186,1273703873⟩]⟩
 else ⟨11138994765,-10526371450,0,0,0,0,0,0,0,[],[⟨1,2,186,1443371202⟩]⟩))
 else (if j < 777 then ⟨9497576332,-11102864254,0,0,0,0,0,0,0,[],[⟨1,2,186,1692456308⟩]⟩
 else (if j < 781 then ⟨7797816257,-9497972518,0,31754851,0,0,0,0,0,[],[⟨1,2,186,1598732582⟩]⟩
 else ⟨0,-7447483253,0,11933800,0,0,0,0,0,[],[⟨1,2,186,1489102414⟩]⟩))))))))

def p33_e34 : Book := ⟨33,true,false,-143724727154,-218349529937,0,375375054,20325831894,593449512298,175631210,41816955,⟨121,18,12,0,0,0,0,34⟩,p33_e34Rates⟩
def p33_e34Root : AcrossRates := ⟨0,0,0,109458232,22635520,-22635520,6,80⟩

theorem p33_e34_upper : weightedUpper p33_e34 = -49849477167 := by decide +kernel

theorem p33_e34_private : PrivOK p33_e34 := by
  have a : groups.all (fun p => (p33_e34.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_e34Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_e34Test0 : p33_e34Keys0.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_e34Test2 : p33_e34Keys2.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_e34Test4 : p33_e34Keys4.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_e34Test6 : p33_e34Keys6.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_e34Test8 : p33_e34Keys8.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_e34Test10 : p33_e34Keys10.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_e34Test12 : p33_e34Keys12.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_e34Test14 : p33_e34Keys14.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_e34Test16 : p33_e34Keys16.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_e34Test18 : p33_e34Keys18.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_e34Test20 : p33_e34Keys20.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_e34Test22 : p33_e34Keys22.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_e34Test24 : p33_e34Keys24.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_e34Test26 : p33_e34Keys26.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_e34Test28 : p33_e34Keys28.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_e34Test30 : p33_e34Keys30.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_e34Test32 : p33_e34Keys32.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_e34Test34 : p33_e34Keys34.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_e34Test36 : p33_e34Keys36.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_e34Test38 : p33_e34Keys38.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_e34Test40 : p33_e34Keys40.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_e34Test42 : p33_e34Keys42.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_e34Test44 : p33_e34Keys44.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_e34Test46 : p33_e34Keys46.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_e34Test48 : p33_e34Keys48.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_e34Test50 : p33_e34Keys50.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_e34Test52 : p33_e34Keys52.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_e34Test54 : p33_e34Keys54.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_e34Test56 : p33_e34Keys56.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_e34Test58 : p33_e34Keys58.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_e34Test60 : p33_e34Keys60.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_e34Test62 : p33_e34Keys62.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_e34Test64 : p33_e34Keys64.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_e34Test66 : p33_e34Keys66.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_e34Test68 : p33_e34Keys68.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_e34Test70 : p33_e34Keys70.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_e34Test72 : p33_e34Keys72.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_e34Test74 : p33_e34Keys74.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_e34Test76 : p33_e34Keys76.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_e34Test78 : p33_e34Keys78.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_e34Test80 : p33_e34Keys80.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_e34Test82 : p33_e34Keys82.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_e34Test84 : p33_e34Keys84.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_e34Test86 : p33_e34Keys86.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_e34Test88 : p33_e34Keys88.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_e34Test90 : p33_e34Keys90.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_e34Test92 : p33_e34Keys92.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_e34Test94 : p33_e34Keys94.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_e34Test96 : p33_e34Keys96.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_e34Test98 : p33_e34Keys98.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_e34Test100 : p33_e34Keys100.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_e34Test102 : p33_e34Keys102.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_e34Test104 : p33_e34Keys104.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_e34Test106 : p33_e34Keys106.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_e34Test108 : p33_e34Keys108.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_e34Test110 : p33_e34Keys110.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_e34Test112 : p33_e34Keys112.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_e34Test114 : p33_e34Keys114.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_e34Test116 : p33_e34Keys116.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_e34Test118 : p33_e34Keys118.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_e34Test120 : p33_e34Keys120.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_e34Test122 : p33_e34Keys122.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_e34Test124 : p33_e34Keys124.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_e34Test126 : p33_e34Keys126.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_e34Test128 : p33_e34Keys128.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_e34Test130 : p33_e34Keys130.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_e34Test132 : p33_e34Keys132.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_e34Test134 : p33_e34Keys134.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_e34Test136 : p33_e34Keys136.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_e34Test138 : p33_e34Keys138.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_e34Test140 : p33_e34Keys140.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_e34Test142 : p33_e34Keys142.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_e34Test144 : p33_e34Keys144.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_e34Test146 : p33_e34Keys146.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_e34Test148 : p33_e34Keys148.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_e34Test150 : p33_e34Keys150.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_e34Test152 : p33_e34Keys152.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_e34Test154 : p33_e34Keys154.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_e34Test156 : p33_e34Keys156.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_e34Test158 : p33_e34Keys158.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel
private def p33_e34Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_e34Test160 : p33_e34Keys160.all (acrossTest p33_e34 p33_e34Root) = true := by decide +kernel

theorem p33_e34_checked : AcrossChecked p33_e34 p33_e34Root := by
  apply across_of_test
  rw [show groups = p33_e34Keys0 ++ p33_e34Keys2 ++ p33_e34Keys4 ++ p33_e34Keys6 ++ p33_e34Keys8 ++ p33_e34Keys10 ++ p33_e34Keys12 ++ p33_e34Keys14 ++ p33_e34Keys16 ++ p33_e34Keys18 ++ p33_e34Keys20 ++ p33_e34Keys22 ++ p33_e34Keys24 ++ p33_e34Keys26 ++ p33_e34Keys28 ++ p33_e34Keys30 ++ p33_e34Keys32 ++ p33_e34Keys34 ++ p33_e34Keys36 ++ p33_e34Keys38 ++ p33_e34Keys40 ++ p33_e34Keys42 ++ p33_e34Keys44 ++ p33_e34Keys46 ++ p33_e34Keys48 ++ p33_e34Keys50 ++ p33_e34Keys52 ++ p33_e34Keys54 ++ p33_e34Keys56 ++ p33_e34Keys58 ++ p33_e34Keys60 ++ p33_e34Keys62 ++ p33_e34Keys64 ++ p33_e34Keys66 ++ p33_e34Keys68 ++ p33_e34Keys70 ++ p33_e34Keys72 ++ p33_e34Keys74 ++ p33_e34Keys76 ++ p33_e34Keys78 ++ p33_e34Keys80 ++ p33_e34Keys82 ++ p33_e34Keys84 ++ p33_e34Keys86 ++ p33_e34Keys88 ++ p33_e34Keys90 ++ p33_e34Keys92 ++ p33_e34Keys94 ++ p33_e34Keys96 ++ p33_e34Keys98 ++ p33_e34Keys100 ++ p33_e34Keys102 ++ p33_e34Keys104 ++ p33_e34Keys106 ++ p33_e34Keys108 ++ p33_e34Keys110 ++ p33_e34Keys112 ++ p33_e34Keys114 ++ p33_e34Keys116 ++ p33_e34Keys118 ++ p33_e34Keys120 ++ p33_e34Keys122 ++ p33_e34Keys124 ++ p33_e34Keys126 ++ p33_e34Keys128 ++ p33_e34Keys130 ++ p33_e34Keys132 ++ p33_e34Keys134 ++ p33_e34Keys136 ++ p33_e34Keys138 ++ p33_e34Keys140 ++ p33_e34Keys142 ++ p33_e34Keys144 ++ p33_e34Keys146 ++ p33_e34Keys148 ++ p33_e34Keys150 ++ p33_e34Keys152 ++ p33_e34Keys154 ++ p33_e34Keys156 ++ p33_e34Keys158 ++ p33_e34Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_e34Test0, p33_e34Test2, p33_e34Test4, p33_e34Test6, p33_e34Test8, p33_e34Test10, p33_e34Test12, p33_e34Test14, p33_e34Test16, p33_e34Test18, p33_e34Test20, p33_e34Test22, p33_e34Test24, p33_e34Test26, p33_e34Test28, p33_e34Test30, p33_e34Test32, p33_e34Test34, p33_e34Test36, p33_e34Test38, p33_e34Test40, p33_e34Test42, p33_e34Test44, p33_e34Test46, p33_e34Test48, p33_e34Test50, p33_e34Test52, p33_e34Test54, p33_e34Test56, p33_e34Test58, p33_e34Test60, p33_e34Test62, p33_e34Test64, p33_e34Test66, p33_e34Test68, p33_e34Test70, p33_e34Test72, p33_e34Test74, p33_e34Test76, p33_e34Test78, p33_e34Test80, p33_e34Test82, p33_e34Test84, p33_e34Test86, p33_e34Test88, p33_e34Test90, p33_e34Test92, p33_e34Test94, p33_e34Test96, p33_e34Test98, p33_e34Test100, p33_e34Test102, p33_e34Test104, p33_e34Test106, p33_e34Test108, p33_e34Test110, p33_e34Test112, p33_e34Test114, p33_e34Test116, p33_e34Test118, p33_e34Test120, p33_e34Test122, p33_e34Test124, p33_e34Test126, p33_e34Test128, p33_e34Test130, p33_e34Test132, p33_e34Test134, p33_e34Test136, p33_e34Test138, p33_e34Test140, p33_e34Test142, p33_e34Test144, p33_e34Test146, p33_e34Test148, p33_e34Test150, p33_e34Test152, p33_e34Test154, p33_e34Test156, p33_e34Test158, p33_e34Test160]

end Erdos151.Order67.Master
