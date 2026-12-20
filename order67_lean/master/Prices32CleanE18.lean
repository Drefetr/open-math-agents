import order67_lean.master.CleanCheck

/-! Integer prices for H = 32, no exterior marks, with 18 ≤ E ≤ 20. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def p32_cleanRates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,-81011198776,0,4560510331,0,70462031189,0,0,[(10,58801085873)],[]⟩
 else ⟨0,0,0,0,48531508366,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,-22593017087,2330828252,4560510331,0,6891338583,0,5906861642,[(10,42061153924)],[]⟩
 else (if j < 57 then ⟨0,0,-94793875942,0,4560510331,0,76789119230,0,0,[(9,58063399114)],[]⟩
 else ⟨-5098887748505,0,0,0,4560510331,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-18646626014,0,-36375694252,2330828252,4560510331,0,6891338583,0,0,[(9,38945512893)],[]⟩
 else ⟨0,-781580384820,-81011198776,0,4560510331,0,72810967980,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-5149129789829,0,0,4560510331,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-801993672370,-9308320331,984476940,5906861642,0,6916402113,0,5906861642,[(9,41401884703)],[]⟩
 else ⟨-13782677165,0,-108576553107,0,4560510331,0,84258984996,0,0,[],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-2284743874253,0,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨-32429303179,0,-50158371417,2330828252,4560510331,0,6891338583,0,0,[(8,35050961603)],[]⟩)
 else (if j < 117 then ⟨0,-825429834083,-94793875942,0,4560510331,0,79153550922,0,0,[],[]⟩
 else (if j < 118 then ⟨0,-4651729789829,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨-18646626014,-873727897697,-36518747338,2330828252,4560510331,0,6891338583,0,0,[(8,38983732166)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-772459364158,-81011198776,0,4560510331,0,75079374552,0,0,[],[]⟩
 else ⟨0,-2366985915576,0,0,4560510331,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-792872651708,-9415610146,984476940,5906861642,0,6891338583,71526543,5906861642,[(9,35050961603)],[]⟩
 else (if j < 169 then ⟨-27565354331,0,-122359230272,0,4560510331,0,93153141862,0,0,[],[]⟩
 else ⟨-1346695916168,0,0,0,4560510331,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-46211980345,0,-63941048583,2330828252,4560510331,0,16718064022,0,0,[(7,30043681374)],[]⟩
 else ⟨-13782677165,-877542105547,-108576553107,0,4560510331,0,86314098797,0,0,[],[]⟩)
 else (if j < 174 then ⟨-13782677165,-4126764435498,0,0,4560510331,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-32429303179,-928820327085,-50301424504,2330828252,4560510331,0,6891338583,136599408037,0,[(7,54052477452)],[]⟩
 else ⟨0,-817990312000,-94793875942,0,4560510331,0,81000692944,0,0,[],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-2134285915576,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨-18646626014,-864606877035,-36661800424,2330828252,4560510331,0,7852266109,0,0,[(7,36537344183)],[]⟩)
 else (if j < 181 then ⟨0,-763338343497,-81011198776,0,4560510331,0,76967933053,0,0,[],[]⟩
 else (if j < 182 then ⟨0,-1460937957492,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨0,-768000000000,0,0,6891338583,0,6891338583,0,0,[(7,38079610109)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-41348031496,0,-136141907438,0,4560510331,0,103797699212,0,0,[],[]⟩
 else ⟨-877671937126,0,0,0,4560510331,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-59994657510,0,-77723725748,2330828252,4560510331,0,23268439426,0,0,[(6,23367307736)],[]⟩
 else (if j < 229 then ⟨-27565354331,-951623541134,-122359230272,0,4560510331,0,93914191770,0,0,[],[]⟩
 else ⟨-27565354331,-3574233726837,0,0,4560510331,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-46211980345,-998240106169,-64084101669,2330828252,4560510331,0,6891338583,364693677999,0,[(6,89393281486)],[]⟩
 else ⟨-13782677165,-875483613561,-108576553107,0,4560510331,0,86741869129,0,0,[],[]⟩)
 else (if j < 234 then ⟨-13782677165,-1887803238411,0,0,4560510331,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-32429303179,-928720424932,-50444477590,2330828252,4560510331,0,6891338583,120268927017,0,[(6,53899517073)],[]⟩
 else ⟨0,-813328655497,-94793875942,0,4560510331,0,81368668059,0,0,[],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-1316471290825,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨-1144424689,-825690652781,-14927101854,143053086,6748285497,0,6891338583,49326822454,858318517,[(6,43343618765)],[]⟩)
 else (if j < 241 then ⟨0,-1274721441152,-81011198776,0,4560510331,0,32572718878,0,0,[(9,9369581308)],[]⟩
 else (if j < 242 then ⟨0,-1023913978450,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨0,-768000000000,0,0,6891338583,0,6891338583,0,0,[(6,35050961603)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-55130708661,0,-149924584603,0,4560510331,0,116476465171,0,0,[],[]⟩
 else ⟨-596257549701,0,0,0,4560510331,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-41348031496,-1025174728257,-136141907438,0,4560510331,0,101817351869,0,0,[],[]⟩
 else (if j < 288 then ⟨-41348031496,-2994137663845,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨-27565354331,-951623541134,-122359230272,0,4560510331,0,90674033270,0,0,[],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-27565354331,-1627537884080,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨-13782677165,-1465681546519,-108576553107,0,4560510331,0,31198639447,0,0,[(9,10743660740)],[]⟩)
 else (if j < 294 then ⟨-13782677165,-1162816172715,0,0,4560510331,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-25809056843,-913824870675,-42324214578,1503297460,5388041123,0,6891338583,215305634775,0,[(10,35050961603)],[]⟩
 else ⟨0,-1178634268646,-94793875942,0,4560510331,0,34921474092,0,0,[(9,7020826094)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-440941291812,-813328655497,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨0,-822651968504,-13782677165,0,6891338583,0,6891338583,210305769621,0,[(10,35050961603)],[]⟩)
 else (if j < 301 then ⟨0,-1001813735297,-81726464207,89408179,4560510331,0,38845477140,0,536449073,[(9,3096823046)],[]⟩
 else (if j < 302 then ⟨0,-774499591025,0,0,4560510331,0,0,0,0,[],[]⟩
 else ⟨0,-769287477775,-715265431,71526543,6819812040,0,6891338583,224231499872,0,[(10,35050961603)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨291867525164,0,-681986078547,41942300186,0,4560510331,200609954015,0,0,[(10,13593405836)],[]⟩
 else ⟨57251768397,0,0,984476940,0,4560510331,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨305507149243,-1171645524513,-668203401382,41942300186,0,4560510331,165251864523,0,0,[],[]⟩
 else (if j < 344 then ⟨617721176958,-3083337315730,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else ⟨319146773323,-1101887343217,-654420724216,41942300186,0,4560510331,134570321466,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨631503854123,-1429494444379,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else ⟨332786397402,-1032129161920,-640638047051,41942300186,0,4560510331,108565324844,0,0,[],[]⟩)
 else (if j < 352 then ⟨645286531289,-869025035818,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else (if j < 353 then ⟨346426021481,-966291482105,-626855369886,41942300186,0,4560510331,86583457743,0,0,[],[]⟩
 else ⟨659069208454,-565898992955,0,984476940,0,4560510331,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨342316515393,-750171971387,-557102033671,34197254490,7745045696,4560510331,82283507173,0,0,[],[]⟩
 else ⟨668190229116,-364777965070,0,984476940,0,4560510331,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-577663369212,-488757618627,28125750570,5082204940,4560510331,61728700769,0,0,[(3,7441515058),(10,16749492769)],[]⟩
 else (if j < 392 then ⟨0,-227656939593,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else ⟨278084847999,0,-695768755712,41942300186,0,4560510331,280950267261,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨206217886448,0,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else (if j < 397 then ⟨291724472078,-1258963495377,-681986078547,41942300186,0,4560510331,224308236350,0,0,[],[]⟩
 else ⟨586201092164,-2618149710038,0,5132722675,0,4560510331,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨305364096157,-1171645524513,-668203401382,41942300186,0,4560510331,176875998786,0,0,[],[]⟩
 else (if j < 404 then ⟨617721176958,-1192782381150,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else ⟨319003720237,-1092766322555,-654420724216,41942300186,0,4560510331,137071285401,0,0,[],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨631503854123,-731072111776,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else ⟨332643344316,-1023008141258,-640638047051,41942300186,0,4560510331,103141264085,0,0,[],[]⟩)
 else (if j < 412 then ⟨645286531289,-493325638506,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else (if j < 413 then ⟨339777658638,-832218080126,-576874417359,35694681120,6247619066,4560510331,91368694420,0,0,[],[]⟩
 else ⟨659069208454,-332364683678,0,984476940,0,4560510331,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨540329746809,-533769070390,-502540295793,19391405894,22550894292,4560510331,94951295484,0,0,[],[]⟩
 else ⟨668190229116,-209019545320,0,984476940,0,4560510331,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-498667591143,-493419275131,19391405894,22550894292,4560510331,70717521417,0,0,[(10,7565915030)],[]⟩
 else (if j < 452 then ⟨0,-104808471122,0,0,984476940,4560510331,0,0,0,[],[]⟩
 else ⟨350909960208,-1346281466240,-695768755712,41942300186,0,0,331902902125,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨572418414999,-2139415364930,0,5132722675,0,4560510331,0,0,0,[],[]⟩
 else ⟨291581418992,-1258963495377,-681986078547,41942300186,0,4560510331,241122466683,0,0,[],[]⟩)
 else (if j < 460 then ⟨586630251422,-1024894628978,0,5061196132,0,4560510331,0,0,0,[],[]⟩
 else (if j < 461 then ⟨305221043071,-1171645524513,-668203401382,41942300186,0,4560510331,174198721260,0,0,[],[]⟩
 else ⟨600842087846,-643913159378,0,4989669589,0,4560510331,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨318860667151,-1084327553650,-654420724216,41942300186,0,4560510331,122010645194,0,0,[],[]⟩
 else ⟨631503854123,-397860945474,0,984476940,0,4560510331,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨382481243756,-884315656253,-590657094524,35694681120,6247619066,4560510331,115914725488,0,0,[],[]⟩
 else (if j < 472 then ⟨645286531289,-280706000118,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else ⟨526547069644,-588421038894,-516322972958,19391405894,22550894292,4560510331,120442531361,0,0,[],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨659069208454,-198008477493,0,984476940,0,4560510331,0,0,0,[],[]⟩
 else ⟨580184078826,-417798803126,-507201952296,9727216956,32215083231,4560510331,102773844832,0,0,[],[]⟩)
 else (if j < 480 then ⟨672128136878,-107681834282,0,0,984476940,4560510331,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-340173977712,-498080931634,7812812213,34129487973,4560510331,113133641093,0,0,[(9,4750064572)],[]⟩
 else ⟨0,-44978081523,0,0,984476940,4560510331,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-362975076601,-566589732771,0,0,0,41942300186,0,0,[],[]⟩
 else ⟨202674312595,-1790559249819,0,60453874502,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-291310039730,-557468712109,0,0,0,41942300186,0,0,[],[]⟩
 else (if j < 520 then ⟨587059410681,-545998510602,0,4989669589,0,4560510331,0,0,0,[],[]⟩
 else ⟨0,-222124070778,-548347691447,0,0,0,41942300186,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨621659084720,-302276567403,0,0,0,4560510331,0,0,0,[],[]⟩
 else ⟨0,-171198591152,-539226670785,0,0,0,41942300186,0,0,[],[]⟩)
 else (if j < 528 then ⟨635441761885,-215363986975,0,0,0,4560510331,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-120273111525,-530105650124,0,0,0,41942300186,0,0,[],[]⟩
 else ⟨649224439050,-152828040969,0,0,0,4560510331,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-86684018708,-520984629462,0,0,0,41942300186,0,0,[],[]⟩
 else ⟨489931291220,-50199936061,0,0,0,4560510331,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-61584050678,-511863608800,0,0,0,41942300186,0,0,[],[]⟩
 else (if j < 540 then ⟨523020732935,-25099968030,0,0,0,4560510331,0,0,0,[],[]⟩
 else ⟨0,-36484082648,-502742588138,0,0,0,41942300186,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,0,0,0,7989473684,4560510331,0,0,0,[],[]⟩
 else ⟨290528064671,-1526568834332,0,49454273857,20977540481,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-292099683757,-562130368613,0,0,0,41942300186,0,0,[],[]⟩
 else (if j < 580 then ⟨689891214915,-282080284977,0,1238833086,14088058840,0,0,0,0,[],[]⟩
 else ⟨0,-214719687149,-553009347951,0,0,0,41942300186,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨711152654305,-191362111574,0,286106172,15409636352,0,0,0,0,[],[]⟩
 else ⟨0,-162077570490,-543888327289,0,0,0,41942300186,0,0,[],[]⟩)
 else (if j < 588 then ⟨635441761885,-155581731865,0,0,13344602346,4560510331,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-111152090864,-534767306627,0,0,0,41942300186,0,0,[],[]⟩
 else ⟨649224439050,-87452339396,0,0,4528504641,4560510331,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-77562998046,-525646285965,0,0,0,41942300186,0,0,[],[]⟩
 else ⟨663007116216,-50199936061,0,0,2239008940,4560510331,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-52463030016,-516525265303,0,0,0,41942300186,0,0,[],[]⟩
 else (if j < 600 then ⟨691135259014,-25099968030,0,0,8939829791,3610154224,0,0,0,[],[]⟩
 else ⟨0,-27363061986,-507404244641,0,0,0,41942300186,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,0,0,0,7989473684,4560510331,0,0,0,[],[]⟩
 else ⟨791808546464,-254606111833,0,0,0,0,0,0,0,[],[⟨1,2,122,19034981893⟩]⟩)
 else (if j < 641 then ⟨0,-221224290913,-557671004454,0,0,0,41942300186,0,0,[],[]⟩
 else (if j < 644 then ⟨783609842520,-160796456693,0,0,0,661023622,0,0,0,[],[⟨1,2,122,13993503937⟩]⟩
 else ⟨0,-152956549828,-548549983792,0,0,0,41942300186,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨749730708661,-123086614173,0,0,0,0,0,0,0,[],[⟨2,1,286,7692913386⟩]⟩
 else ⟨0,-102031070202,-539428963130,0,0,0,41942300186,0,0,[],[]⟩)
 else (if j < 652 then ⟨664812714201,-90966803299,0,0,0,4560510331,0,0,0,[],[⟨2,1,286,5196091717⟩]⟩
 else (if j < 653 then ⟨0,-68441977384,-530307942469,0,0,0,41942300186,0,0,[],[]⟩
 else ⟨705175066900,-107525661151,0,840749290,0,4560510331,0,0,0,[],[⟨1,1,136,15272801048⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-43342009354,-521186921807,0,0,0,41942300186,0,0,[],[]⟩
 else ⟨523761242682,-46005124400,0,0,0,4560510331,0,0,0,[],[⟨2,1,286,7326364322⟩]⟩)
 else (if j < 661 then ⟨0,-18242041324,-512065901145,0,0,0,41942300186,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-68987410000,0,0,0,4560510331,0,0,0,[],[⟨2,1,286,10451114741⟩]⟩
 else ⟨749303937008,-182173228346,0,0,0,0,0,0,0,[],[⟨1,1,162,18217322835⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨763086614173,-145738582677,0,0,0,0,0,0,0,[],[⟨1,1,162,18217322835⟩]⟩
 else ⟨765543307087,-137618897638,0,0,8494488189,0,0,0,0,[],[⟨1,1,162,12554330709⟩]⟩)
 else (if j < 717 then ⟨670325889542,-157908534802,0,0,11389781162,4560510331,0,0,0,[],[⟨1,1,162,10770955688⟩]⟩
 else (if j < 721 then ⟨563514504717,-151844480862,0,0,26048788063,4560510331,0,0,0,[],[]⟩
 else ⟨0,-163723130697,0,0,22114652111,4560510331,0,0,0,[],[⟨1,1,162,8203928206⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨694601878798,-352998428766,0,724904779,0,0,0,0,0,[],[⟨1,2,186,33560071408⟩]⟩
 else (if j < 769 then ⟨706378122430,-314791830739,0,0,0,0,0,0,0,[],[⟨1,2,186,34759840619⟩]⟩
 else ⟨703843791565,-300032570006,0,0,0,0,0,0,0,[],[⟨1,2,186,36702399207⟩]⟩))
 else (if j < 777 then ⟨627479624727,-256826470093,0,0,0,0,0,0,0,[],[⟨1,2,186,36613040710⟩]⟩
 else (if j < 781 then ⟨693676727738,-282410320098,0,0,0,0,0,0,0,[],[⟨1,2,186,41437250065⟩]⟩
 else ⟨0,-271559534270,0,0,0,0,0,0,0,[],[⟨1,2,186,43658985432⟩]⟩))))))))

def p32_clean : Book := ⟨32,true,false,6193850393701,-6212033070866,0,-81011198776,1466666667,7879918110236,4560510331,984476940,⟨98,20,14,1,0,2,0,0⟩,p32_cleanRates⟩
def p32_cleanRoot : AcrossRates := ⟨8000000000,0,0,128000000000,-465413420737,526417760456,8,20⟩

theorem p32_clean_upper : weightedUpper p32_clean = -285173196416 := by decide +kernel

theorem p32_clean_private : PrivOK p32_clean := by
  have a : groups.all (fun p => (p32_clean.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p32_cleanKeys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p32_cleanTest0 : p32_cleanKeys0.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p32_cleanTest2 : p32_cleanKeys2.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p32_cleanTest4 : p32_cleanKeys4.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p32_cleanTest6 : p32_cleanKeys6.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p32_cleanTest8 : p32_cleanKeys8.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p32_cleanTest10 : p32_cleanKeys10.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p32_cleanTest12 : p32_cleanKeys12.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p32_cleanTest14 : p32_cleanKeys14.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p32_cleanTest16 : p32_cleanKeys16.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p32_cleanTest18 : p32_cleanKeys18.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p32_cleanTest20 : p32_cleanKeys20.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p32_cleanTest22 : p32_cleanKeys22.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p32_cleanTest24 : p32_cleanKeys24.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p32_cleanTest26 : p32_cleanKeys26.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p32_cleanTest28 : p32_cleanKeys28.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p32_cleanTest30 : p32_cleanKeys30.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p32_cleanTest32 : p32_cleanKeys32.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p32_cleanTest34 : p32_cleanKeys34.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p32_cleanTest36 : p32_cleanKeys36.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p32_cleanTest38 : p32_cleanKeys38.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p32_cleanTest40 : p32_cleanKeys40.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p32_cleanTest42 : p32_cleanKeys42.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p32_cleanTest44 : p32_cleanKeys44.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p32_cleanTest46 : p32_cleanKeys46.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p32_cleanTest48 : p32_cleanKeys48.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p32_cleanTest50 : p32_cleanKeys50.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p32_cleanTest52 : p32_cleanKeys52.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p32_cleanTest54 : p32_cleanKeys54.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p32_cleanTest56 : p32_cleanKeys56.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p32_cleanTest58 : p32_cleanKeys58.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p32_cleanTest60 : p32_cleanKeys60.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p32_cleanTest62 : p32_cleanKeys62.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p32_cleanTest64 : p32_cleanKeys64.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p32_cleanTest66 : p32_cleanKeys66.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p32_cleanTest68 : p32_cleanKeys68.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p32_cleanTest70 : p32_cleanKeys70.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p32_cleanTest72 : p32_cleanKeys72.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p32_cleanTest74 : p32_cleanKeys74.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p32_cleanTest76 : p32_cleanKeys76.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p32_cleanTest78 : p32_cleanKeys78.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p32_cleanTest80 : p32_cleanKeys80.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p32_cleanTest82 : p32_cleanKeys82.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p32_cleanTest84 : p32_cleanKeys84.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p32_cleanTest86 : p32_cleanKeys86.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p32_cleanTest88 : p32_cleanKeys88.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p32_cleanTest90 : p32_cleanKeys90.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p32_cleanTest92 : p32_cleanKeys92.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p32_cleanTest94 : p32_cleanKeys94.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p32_cleanTest96 : p32_cleanKeys96.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p32_cleanTest98 : p32_cleanKeys98.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p32_cleanTest100 : p32_cleanKeys100.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p32_cleanTest102 : p32_cleanKeys102.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p32_cleanTest104 : p32_cleanKeys104.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p32_cleanTest106 : p32_cleanKeys106.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p32_cleanTest108 : p32_cleanKeys108.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p32_cleanTest110 : p32_cleanKeys110.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p32_cleanTest112 : p32_cleanKeys112.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p32_cleanTest114 : p32_cleanKeys114.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p32_cleanTest116 : p32_cleanKeys116.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p32_cleanTest118 : p32_cleanKeys118.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p32_cleanTest120 : p32_cleanKeys120.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p32_cleanTest122 : p32_cleanKeys122.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p32_cleanTest124 : p32_cleanKeys124.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p32_cleanTest126 : p32_cleanKeys126.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p32_cleanTest128 : p32_cleanKeys128.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p32_cleanTest130 : p32_cleanKeys130.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p32_cleanTest132 : p32_cleanKeys132.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p32_cleanTest134 : p32_cleanKeys134.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p32_cleanTest136 : p32_cleanKeys136.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p32_cleanTest138 : p32_cleanKeys138.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p32_cleanTest140 : p32_cleanKeys140.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p32_cleanTest142 : p32_cleanKeys142.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p32_cleanTest144 : p32_cleanKeys144.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p32_cleanTest146 : p32_cleanKeys146.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p32_cleanTest148 : p32_cleanKeys148.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p32_cleanTest150 : p32_cleanKeys150.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p32_cleanTest152 : p32_cleanKeys152.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p32_cleanTest154 : p32_cleanKeys154.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p32_cleanTest156 : p32_cleanKeys156.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p32_cleanTest158 : p32_cleanKeys158.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel
private def p32_cleanKeys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p32_cleanTest160 : p32_cleanKeys160.all (cleanTest p32_clean p32_cleanRoot) = true := by decide +kernel

theorem p32_clean_checked : CleanChecked p32_clean p32_cleanRoot := by
  apply clean_of_test
  rw [show groups = p32_cleanKeys0 ++ p32_cleanKeys2 ++ p32_cleanKeys4 ++ p32_cleanKeys6 ++ p32_cleanKeys8 ++ p32_cleanKeys10 ++ p32_cleanKeys12 ++ p32_cleanKeys14 ++ p32_cleanKeys16 ++ p32_cleanKeys18 ++ p32_cleanKeys20 ++ p32_cleanKeys22 ++ p32_cleanKeys24 ++ p32_cleanKeys26 ++ p32_cleanKeys28 ++ p32_cleanKeys30 ++ p32_cleanKeys32 ++ p32_cleanKeys34 ++ p32_cleanKeys36 ++ p32_cleanKeys38 ++ p32_cleanKeys40 ++ p32_cleanKeys42 ++ p32_cleanKeys44 ++ p32_cleanKeys46 ++ p32_cleanKeys48 ++ p32_cleanKeys50 ++ p32_cleanKeys52 ++ p32_cleanKeys54 ++ p32_cleanKeys56 ++ p32_cleanKeys58 ++ p32_cleanKeys60 ++ p32_cleanKeys62 ++ p32_cleanKeys64 ++ p32_cleanKeys66 ++ p32_cleanKeys68 ++ p32_cleanKeys70 ++ p32_cleanKeys72 ++ p32_cleanKeys74 ++ p32_cleanKeys76 ++ p32_cleanKeys78 ++ p32_cleanKeys80 ++ p32_cleanKeys82 ++ p32_cleanKeys84 ++ p32_cleanKeys86 ++ p32_cleanKeys88 ++ p32_cleanKeys90 ++ p32_cleanKeys92 ++ p32_cleanKeys94 ++ p32_cleanKeys96 ++ p32_cleanKeys98 ++ p32_cleanKeys100 ++ p32_cleanKeys102 ++ p32_cleanKeys104 ++ p32_cleanKeys106 ++ p32_cleanKeys108 ++ p32_cleanKeys110 ++ p32_cleanKeys112 ++ p32_cleanKeys114 ++ p32_cleanKeys116 ++ p32_cleanKeys118 ++ p32_cleanKeys120 ++ p32_cleanKeys122 ++ p32_cleanKeys124 ++ p32_cleanKeys126 ++ p32_cleanKeys128 ++ p32_cleanKeys130 ++ p32_cleanKeys132 ++ p32_cleanKeys134 ++ p32_cleanKeys136 ++ p32_cleanKeys138 ++ p32_cleanKeys140 ++ p32_cleanKeys142 ++ p32_cleanKeys144 ++ p32_cleanKeys146 ++ p32_cleanKeys148 ++ p32_cleanKeys150 ++ p32_cleanKeys152 ++ p32_cleanKeys154 ++ p32_cleanKeys156 ++ p32_cleanKeys158 ++ p32_cleanKeys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p32_cleanTest0, p32_cleanTest2, p32_cleanTest4, p32_cleanTest6, p32_cleanTest8, p32_cleanTest10, p32_cleanTest12, p32_cleanTest14, p32_cleanTest16, p32_cleanTest18, p32_cleanTest20, p32_cleanTest22, p32_cleanTest24, p32_cleanTest26, p32_cleanTest28, p32_cleanTest30, p32_cleanTest32, p32_cleanTest34, p32_cleanTest36, p32_cleanTest38, p32_cleanTest40, p32_cleanTest42, p32_cleanTest44, p32_cleanTest46, p32_cleanTest48, p32_cleanTest50, p32_cleanTest52, p32_cleanTest54, p32_cleanTest56, p32_cleanTest58, p32_cleanTest60, p32_cleanTest62, p32_cleanTest64, p32_cleanTest66, p32_cleanTest68, p32_cleanTest70, p32_cleanTest72, p32_cleanTest74, p32_cleanTest76, p32_cleanTest78, p32_cleanTest80, p32_cleanTest82, p32_cleanTest84, p32_cleanTest86, p32_cleanTest88, p32_cleanTest90, p32_cleanTest92, p32_cleanTest94, p32_cleanTest96, p32_cleanTest98, p32_cleanTest100, p32_cleanTest102, p32_cleanTest104, p32_cleanTest106, p32_cleanTest108, p32_cleanTest110, p32_cleanTest112, p32_cleanTest114, p32_cleanTest116, p32_cleanTest118, p32_cleanTest120, p32_cleanTest122, p32_cleanTest124, p32_cleanTest126, p32_cleanTest128, p32_cleanTest130, p32_cleanTest132, p32_cleanTest134, p32_cleanTest136, p32_cleanTest138, p32_cleanTest140, p32_cleanTest142, p32_cleanTest144, p32_cleanTest146, p32_cleanTest148, p32_cleanTest150, p32_cleanTest152, p32_cleanTest154, p32_cleanTest156, p32_cleanTest158, p32_cleanTest160]

end Erdos151.Order67.Master
