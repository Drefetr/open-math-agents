import order67_lean.master.AcrossCheck

/-! Integer prices for H = 33 at 32 ≤ E ≤ 32. -/
namespace Erdos151.Order67.Master
open LowerPrices
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p33_e32Rates (p : Key) : Rates :=
 let j := p.code
 (if j < 405 then (if j < 237 then (if j < 170 then (if j < 113 then (if j < 58 then (if j < 2 then (if j < 1 then ⟨0,0,0,0,822156739,0,959182862,0,0,[(10,864073586)],[]⟩
 else ⟨0,0,0,0,4785168115,0,0,0,0,[],[]⟩)
 else (if j < 56 then ⟨0,0,0,137026123,822156739,0,959182862,0,822156739,[(10,954432646)],[]⟩
 else (if j < 57 then ⟨0,0,-1644313477,0,822156739,0,1823256448,0,0,[],[]⟩
 else ⟨-454875566369,0,0,0,822156739,0,0,0,0,[],[]⟩)))
 else (if j < 61 then (if j < 60 then ⟨-822156739,0,-1918365724,137026123,822156739,0,1023640118,0,822156739,[(9,868464365)],[]⟩
 else ⟨0,-68320369263,0,0,822156739,0,1823256448,0,0,[],[]⟩)
 else (if j < 62 then ⟨0,-485529422729,0,0,822156739,0,0,0,0,[],[]⟩
 else (if j < 112 then ⟨0,-70717939417,-274052246,133198342,822156739,0,959182862,0,799190052,[(9,969082096)],[]⟩
 else ⟨-1644313477,0,-3514703090,0,822156739,0,959182862,0,0,[(7,963530977)],[]⟩))))
 else (if j < 120 then (if j < 116 then (if j < 114 then ⟨-193316815557,0,0,0,822156739,0,0,0,0,[],[]⟩
 else ⟨-2740522462,0,-3836731447,137026123,822156739,0,1237204520,0,0,[(8,761004014)],[]⟩)
 else (if j < 117 then ⟨0,-71759163186,-1644313477,0,822156739,0,1823256448,0,0,[],[]⟩
 else (if j < 118 then ⟨-822156739,-417979956919,0,137026123,822156739,0,0,0,0,[],[]⟩
 else ⟨-822156739,-74499685648,-2192417970,137026123,822156739,0,999233920,0,822156739,[(8,866543399)],[]⟩)))
 else (if j < 122 then (if j < 121 then ⟨0,-67423844020,0,0,822156739,0,2884616412,0,0,[],[]⟩
 else ⟨0,-225485298101,0,0,822156739,0,0,0,0,[],[]⟩)
 else (if j < 168 then ⟨0,-69890314236,-548104492,137026123,822156739,0,977597687,0,822156739,[(8,970439073)],[]⟩
 else (if j < 169 then ⟨-3562679201,0,-5385092702,0,822156739,0,995157521,0,0,[(6,828098927)],[]⟩
 else ⟨-106130565286,0,0,0,822156739,0,0,0,0,[],[]⟩)))))
 else (if j < 224 then (if j < 177 then (if j < 173 then (if j < 172 then ⟨-4658888186,0,-5755097171,137026123,822156739,0,1495892248,0,0,[(7,622840706)],[]⟩
 else ⟨-1644313477,-75488548059,-3514703090,0,822156739,0,959182862,0,0,[(4,864073586)],[]⟩)
 else (if j < 174 then ⟨-138786874208,-74501056170,0,0,822156739,0,0,0,0,[],[]⟩
 else (if j < 176 then ⟨-2740522462,-78229070521,-4110783693,137026123,822156739,0,959182862,6495464091,0,[(7,1671380587)],[]⟩
 else ⟨0,-71006907303,-1644313477,0,822156739,0,959182862,0,0,[(4,1462429132)],[]⟩)))
 else (if j < 180 then (if j < 178 then ⟨0,-192878956657,0,0,822156739,0,0,0,0,[],[]⟩
 else ⟨-822156739,-73611429757,-2466470216,137026123,822156739,0,959182862,0,822156739,[(7,864073586)],[]⟩)
 else (if j < 181 then ⟨0,-67075423270,0,0,822156739,0,2652987424,0,0,[(11,567447380)],[]⟩
 else (if j < 182 then ⟨0,-139813674014,0,0,822156739,0,0,0,0,[],[]⟩
 else ⟨0,-68993788993,-822156739,137026123,822156739,0,959182862,0,822156739,[(7,947638475)],[]⟩))))
 else (if j < 230 then (if j < 226 then (if j < 225 then ⟨-5481044924,0,-7255482315,0,822156739,0,1184762393,0,0,[(5,638494055)],[]⟩
 else ⟨-62537440151,0,0,0,822156739,0,0,0,0,[],[]⟩)
 else (if j < 228 then ⟨-6577253909,0,-7673462894,137026123,822156739,0,959182862,45749889364,0,[(6,864073586)],[]⟩
 else (if j < 229 then ⟨-3562679201,-79217932932,-5385092702,0,822156739,0,1061114603,0,0,[(5,762141845)],[]⟩
 else ⟨-3562679201,-274659457912,0,0,822156739,0,0,0,0,[],[]⟩)))
 else (if j < 233 then (if j < 232 then ⟨-4658888186,-81958455394,-6029149417,137026123,822156739,0,959182862,25758600551,0,[(6,4872442233)],[]⟩
 else ⟨-1644313477,-74653420198,-3514703090,0,822156739,0,2140817272,0,0,[(6,713248751)],[]⟩)
 else (if j < 234 then ⟨-1644313477,-158628301736,0,0,822156739,0,0,0,0,[],[]⟩
 else (if j < 236 then ⟨-2740522462,-77606393194,-4384835940,137026123,822156739,0,959182862,11456861430,822156739,[(6,2629538227)],[]⟩
 else ⟨0,-70721936166,-1644313477,0,822156739,0,2125093752,0,0,[(7,635088718)],[]⟩))))))
 else (if j < 336 then (if j < 289 then (if j < 280 then (if j < 240 then (if j < 238 then ⟨0,-118580988446,0,0,822156739,0,0,0,0,[],[]⟩
 else ⟨-822156739,-73254709936,-2740522462,137026123,822156739,0,986437900,0,822156739,[(6,840511406)],[]⟩)
 else (if j < 241 then ⟨0,-66984660954,0,0,822156739,0,2147692420,0,0,[(7,691117955)],[]⟩
 else (if j < 242 then ⟨0,-97735175063,0,0,822156739,0,0,0,0,[],[]⟩
 else ⟨0,-68821060994,-1096208985,131171431,822156739,0,959182862,0,787028589,[(6,928947062)],[]⟩)))
 else (if j < 284 then (if j < 281 then ⟨-7481558450,0,-9208019729,0,863230640,0,1407558848,0,0,[(4,415697600)],[]⟩
 else ⟨-36381565070,0,0,0,822156739,0,0,0,0,[],[]⟩)
 else (if j < 285 then ⟨-5722425960,-83320578075,-7608120474,0,942847257,0,1105759905,0,0,[(4,717496543)],[]⟩
 else (if j < 288 then ⟨-5481044924,-196696006746,0,0,822156739,0,0,0,0,[],[]⟩
 else ⟨-3836731447,-79291351827,-5755097171,0,959182862,0,959182862,0,0,[(4,749434084),(5,114639502)],[]⟩))))
 else (if j < 297 then (if j < 293 then (if j < 292 then ⟨-32862302541,-78372819959,0,0,822156739,0,0,0,0,[],[]⟩
 else ⟨-1918365724,-75323212908,-3836731447,0,959182862,0,959182862,0,0,[(4,574838073),(5,289235513)],[]⟩)
 else (if j < 294 then ⟨-1918365724,-96069392396,0,0,822156739,0,0,0,0,[],[]⟩
 else (if j < 296 then ⟨-2740522462,-77515630878,-4658888186,137026123,822156739,0,1177190574,3145737478,822156739,[(10,646065874)],[]⟩
 else ⟨-274052246,-71115193434,-1870389612,0,935194806,0,1132450913,0,0,[(5,743950787)],[]⟩)))
 else (if j < 300 then (if j < 298 then ⟨-274052246,-82120804371,0,0,822156739,0,0,0,0,[],[]⟩
 else ⟨-1096208985,-73163947620,-3014574708,137026123,822156739,0,959182862,4877166343,822156739,[(10,864073586)],[]⟩)
 else (if j < 301 then ⟨0,-67600364195,-224948809,22494881,835696300,0,1134676714,0,134969285,[(5,688579734)],[]⟩
 else (if j < 302 then ⟨0,-73093926165,0,0,822156739,0,0,0,0,[],[]⟩
 else ⟨0,-68812264362,-1370261231,137026123,822156739,0,959182862,4428518086,822156739,[(10,864073586)],[]⟩)))))
 else (if j < 356 then (if j < 345 then (if j < 340 then (if j < 337 then ⟨36473491995,0,-22897008882,1239946652,583309796,789086698,1823256448,0,0,[],[]⟩
 else ⟨11975187884,0,0,137026123,0,0,0,0,0,[],[]⟩)
 else (if j < 341 then ⟨37115417879,-49689219536,-21526965341,1302489911,520766537,822156739,1823256448,0,0,[],[]⟩
 else (if j < 344 then ⟨47696185488,-260743620620,0,137026123,0,585288744,0,0,0,[],[]⟩
 else ⟨38133021713,-47668782594,-20672808699,1384213507,439042941,822156739,2974222700,0,0,[],[]⟩)))
 else (if j < 349 then (if j < 348 then ⟨43655667103,-125992481933,0,137026123,0,822156739,0,0,0,[],[]⟩
 else ⟨42050179175,-38399461581,-16194210021,1103492899,719763549,822156739,2349873937,0,0,[(10,284109118)],[]⟩)
 else (if j < 352 then ⟨45299980580,-78044131189,0,137026123,0,822156739,0,0,0,[],[]⟩
 else (if j < 353 then ⟨44517559823,-32105946934,-13527832361,1003994393,819262055,822156739,1707775920,0,0,[(4,964912838)],[]⟩
 else ⟨46944294057,-52837612903,0,137026123,0,822156739,0,0,0,[],[]⟩))))
 else (if j < 393 then (if j < 360 then (if j < 357 then ⟨48040503042,-21670489588,-8593488662,647946364,940523032,822156739,1418263696,0,0,[(4,1496951329)],[]⟩
 else ⟨48588607535,-38734677194,0,137026123,0,822156739,0,0,0,[],[]⟩)
 else (if j < 361 then ⟨0,-18530671841,-7165580731,702047750,1018259067,822156739,959182862,0,0,[(2,1114761138)],[]⟩
 else (if j < 392 then ⟨0,-26260238590,0,137026123,0,822156739,0,0,0,[],[]⟩
 else ⟨42716018437,0,-41366064494,1823256448,0,0,4601015096,0,0,[],[]⟩)))
 else (if j < 400 then (if j < 396 then ⟨21547377663,0,0,137026123,0,0,0,0,0,[],[]⟩
 else (if j < 397 then ⟨50766400492,-47160229986,-23178261787,1022497876,721759248,0,4424774198,0,0,[],[]⟩
 else ⟨57850174513,-225544831409,0,137026123,0,0,0,0,0,[],[]⟩))
 else (if j < 401 then ⟨37936944279,-46327167334,-20606290932,1187405610,635850838,822156739,3851724834,0,0,[],[]⟩
 else (if j < 404 then ⟨47696185488,-106276579219,0,137026123,0,585288744,0,0,0,[],[]⟩
 else ⟨39636530443,-42534076761,-18680628634,1180496524,642759924,822156739,2657402811,0,0,[(3,149646300)],[]⟩)))))))
 else (if j < 541 then (if j < 473 then (if j < 453 then (if j < 416 then (if j < 409 then (if j < 408 then ⟨43655667103,-68436375956,0,137026123,0,822156739,0,0,0,[],[]⟩
 else ⟨42991707454,-34734954614,-15099375487,966638582,856617866,822156739,2074304134,0,0,[],[]⟩)
 else (if j < 412 then ⟨45299980580,-47242795938,0,137026123,0,822156739,0,0,0,[],[]⟩
 else (if j < 413 then ⟨46083414776,-26348507802,-11290780067,726140061,1030145262,822156739,1496639070,0,0,[(3,1471148723)],[]⟩
 else ⟨46944294057,-33540773596,0,137026123,0,822156739,0,0,0,[],[]⟩)))
 else (if j < 420 then (if j < 417 then ⟨47608818951,-22715381101,-9860479186,755867386,1067389061,822156739,1736291209,0,0,[(2,506221927)],[]⟩
 else ⟨48588607535,-25256904754,0,137026123,0,822156739,0,0,0,[],[]⟩)
 else (if j < 421 then ⟨0,-19187187832,-8025746239,776775581,1046480867,822156739,959182862,0,0,[(2,1908998323)],[]⟩
 else (if j < 452 then ⟨0,-17355425547,0,137026123,0,822156739,0,0,0,[],[]⟩
 else ⟨48848034769,-50215219721,-26824774683,1022497876,721759248,0,5955384117,0,0,[],[]⟩))))
 else (if j < 464 then (if j < 457 then (if j < 456 then ⟨-38342577804,-310343538942,0,11921324447,0,0,0,0,0,[],[]⟩
 else ⟨50292993648,-42725348679,-21806343672,862740619,960515829,92338291,4123410102,0,0,[],[]⟩)
 else (if j < 460 then ⟨57576122267,-88612340967,0,137026123,0,0,0,0,0,[],[]⟩
 else (if j < 461 then ⟨56165600993,-32465748190,-16585994402,518880467,1304375981,0,2295465016,0,0,[(2,228825522)],[]⟩
 else ⟨56301919247,-54562122558,0,137026123,0,182407281,0,0,0,[],[]⟩)))
 else (if j < 468 then (if j < 465 then ⟨42980663384,-33736949507,-15310791491,679671170,1143585278,822156739,1946660218,0,0,[(2,1552890561)],[]⟩
 else ⟨43655667103,-40415636060,0,137026123,0,822156739,0,0,0,[],[]⟩)
 else (if j < 469 then ⟨44624976861,-29829154956,-13392425768,679671170,1143585278,822156739,1361692496,0,0,[(2,1554223528)],[]⟩
 else (if j < 472 then ⟨45299980580,-30276620972,0,137026123,0,822156739,0,0,0,[],[]⟩
 else ⟨45880872697,-26570975940,-11862477686,776775581,1046480867,822156739,959182862,0,0,[(2,1361347675)],[]⟩)))))
 else (if j < 521 then (if j < 512 then (if j < 477 then (if j < 476 then ⟨46944294057,-21938402545,0,137026123,0,822156739,0,0,0,[],[]⟩
 else ⟨48147733030,-20692010553,-9087435893,562606563,1260649885,822156739,1164256147,0,0,[(2,1338093079)],[]⟩)
 else (if j < 480 then ⟨48588607535,-16711800285,0,137026123,0,822156739,0,0,0,[],[]⟩
 else (if j < 481 then ⟨0,-17118091392,-7234412590,578942168,1244314280,822156739,959182862,0,0,[(2,1084333860)],[]⟩
 else ⟨0,-9032502287,0,0,137026123,822156739,0,0,0,[],[]⟩)))
 else (if j < 516 then (if j < 513 then ⟨0,-29706884624,-19018659177,0,0,0,1823256448,0,0,[],[]⟩
 else ⟨1415413463,-190247408402,0,6917319008,0,0,0,0,0,[],[]⟩)
 else (if j < 517 then ⟨0,-25636766864,-17374345700,0,0,0,1823256448,0,0,[],[]⟩
 else (if j < 520 then ⟨58398279005,-43574188736,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-21566649104,-15730032222,0,0,0,1823256448,0,0,[],[]⟩))))
 else (if j < 532 then (if j < 525 then (if j < 524 then ⟨60042592483,-27827514819,0,0,0,0,0,0,0,[],[]⟩
 else ⟨0,-17496531344,-14085718745,0,0,0,1823256448,0,0,[],[]⟩)
 else (if j < 528 then ⟨43655667103,-22651348090,0,0,0,822156739,0,0,0,[],[]⟩
 else (if j < 529 then ⟨0,-13426413584,-12441405268,0,0,0,1823256448,0,0,[],[]⟩
 else ⟨41988651618,-15254781333,0,0,0,822156739,0,0,0,[],[]⟩)))
 else (if j < 536 then (if j < 533 then ⟨0,-9356295823,-10797091790,0,0,0,1823256448,0,0,[],[]⟩
 else ⟨45840812344,-11573949722,0,0,0,822156739,0,0,0,[],[]⟩)
 else (if j < 537 then ⟨0,-5286178063,-9152778313,0,0,0,1823256448,0,0,[],[]⟩
 else (if j < 540 then ⟨41642128031,-7893118111,0,0,0,822156739,0,0,0,[],[]⟩
 else ⟨0,-1960298256,-7508464836,0,0,0,1823256448,0,0,[],[]⟩))))))
 else (if j < 645 then (if j < 592 then (if j < 581 then (if j < 576 then (if j < 573 then ⟨0,-4616955653,0,0,0,822156739,0,0,0,[],[]⟩
 else ⟨-692866649,-195750091999,0,7146597491,0,0,0,0,0,[],[]⟩)
 else (if j < 577 then ⟨0,-24077516185,-17648397946,0,0,0,1823256448,0,0,[],[]⟩
 else (if j < 580 then ⟨52038308018,-38309330416,0,760739843,577847744,0,0,0,0,[],[]⟩
 else ⟨0,-20007398425,-16004084469,0,0,0,1823256448,0,0,[],[]⟩)))
 else (if j < 585 then (if j < 584 then ⟨59042441709,-17597842492,0,0,968274911,45381158,0,0,0,[],[]⟩
 else ⟨0,-15937280664,-14359770991,0,0,0,1823256448,0,0,[],[]⟩)
 else (if j < 588 then ⟨54211904675,-14599726621,0,44413433,984509944,360240997,0,0,0,[],[]⟩
 else (if j < 589 then ⟨0,-12088138884,-12715457514,0,0,0,1823256448,0,0,[],[]⟩
 else ⟨55782523773,-10480299086,0,0,1279325422,372808403,0,0,0,[],[]⟩))))
 else (if j < 601 then (if j < 596 then (if j < 593 then ⟨0,-7797045144,-11071144037,0,0,0,1823256448,0,0,[],[]⟩
 else ⟨55917752875,-7743527578,0,0,1487619273,448262621,0,0,0,[],[]⟩)
 else (if j < 597 then ⟨0,-3726927384,-9426830559,0,0,0,1823256448,0,0,[],[]⟩
 else (if j < 600 then ⟨50071928649,-8431942961,0,0,1374205694,760351692,0,0,0,[],[]⟩
 else ⟨0,-315984779,-7782517082,0,0,0,1823256448,0,0,[],[]⟩)))
 else (if j < 640 then (if j < 637 then ⟨0,-6041695989,0,42531399,1212902141,822156739,0,0,0,[],[]⟩
 else ⟨61231047176,-26418152128,0,314533457,0,0,0,0,0,[],[⟨1,2,122,992034730⟩]⟩)
 else (if j < 641 then ⟨0,-18466642969,-16278136715,0,0,0,1823256448,0,0,[],[]⟩
 else (if j < 644 then ⟨60436590509,-18924826002,0,0,0,0,0,0,0,[],[⟨2,1,286,931774869⟩]⟩
 else ⟨0,-14682681562,-14633823238,0,0,0,1823256448,0,0,[],[]⟩)))))
 else (if j < 705 then (if j < 656 then (if j < 649 then (if j < 648 then ⟨62837736189,-13844183730,0,0,0,45381158,0,0,0,[],[⟨2,1,286,808344416⟩]⟩
 else ⟨0,-11027772704,-12989509760,0,0,0,1823256448,0,0,[],[]⟩)
 else (if j < 652 then ⟨56319711592,-11615291367,0,0,0,444127945,0,0,0,[],[⟨2,1,286,745876975⟩]⟩
 else (if j < 653 then ⟨0,-7111501160,-11345196283,0,0,0,1823256448,0,0,[],[]⟩
 else ⟨58696056684,-6986449546,0,0,0,401276730,0,0,0,[],[⟨2,1,286,704212746⟩]⟩)))
 else (if j < 660 then (if j < 657 then ⟨0,-3374225948,-9700882806,0,0,0,1823256448,0,0,[],[]⟩
 else ⟨51430666361,-3181659184,0,0,0,405716860,0,0,0,[],[⟨2,1,286,660282455⟩]⟩)
 else (if j < 661 then ⟨0,0,-8056569328,0,0,0,1823256448,0,0,[],[]⟩
 else (if j < 701 then ⟨0,-2057686232,0,0,0,530183090,0,0,0,[],[⟨2,1,286,648635670⟩]⟩
 else ⟨59906222436,-19358818946,0,0,1592988549,0,0,0,0,[],[⟨1,1,162,342893346⟩]⟩))))
 else (if j < 761 then (if j < 713 then (if j < 709 then ⟨61824588159,-15487055157,0,0,1455962426,0,0,0,0,[],[⟨1,1,162,479919469⟩]⟩
 else ⟨62742803110,-11615291367,0,0,1410581268,45381158,0,0,0,[],[⟨1,1,162,479919469⟩]⟩)
 else (if j < 717 then ⟨59740030397,-8772556393,0,0,1809041256,229743521,0,0,0,[],[]⟩
 else (if j < 721 then ⟨55335545542,-7616475297,0,0,2175559031,143141534,0,0,0,[],[]⟩
 else ⟨0,-2278214437,0,0,927371197,217200119,0,0,0,[],[⟨1,2,156,843034377⟩]⟩)))
 else (if j < 773 then (if j < 765 then ⟨59138155668,-20799555442,0,0,0,0,0,0,0,[],[⟨1,2,186,2079955544⟩]⟩
 else (if j < 769 then ⟨59393154611,-18966161116,0,0,0,0,0,0,0,[],[⟨1,2,186,2283792490⟩]⟩
 else ⟨58854736225,-18124538450,0,0,0,0,0,0,0,[],[⟨1,2,186,2586806603⟩]⟩))
 else (if j < 777 then ⟨57797225775,-14734650309,0,0,0,0,0,0,0,[],[⟨1,2,186,2634994168⟩]⟩
 else (if j < 781 then ⟨61977084065,-13119362310,0,0,0,0,0,0,0,[],[⟨1,2,186,2667936751⟩]⟩
 else ⟨0,-5029493894,0,0,0,0,0,0,0,[],[⟨1,2,186,2090089007⟩]⟩))))))))

def p33_e32 : Book := ⟨33,true,false,164331349006,-631642191127,95942386574,1213704881,3572727273,4442276722076,822156739,137026123,⟨83,23,8,0,0,3,0,0⟩,p33_e32Rates⟩
def p33_e32Root : AcrossRates := ⟨378656546,856628452,25850603222,-10604072340,-15256004480,38452179676,6,32⟩

theorem p33_e32_upper : weightedUpper p33_e32 = -12576721709 := by decide +kernel

theorem p33_e32_private : PrivOK p33_e32 := by
  have a : groups.all (fun p => (p33_e32.rates p).priv.all (allowed p)) = true := by decide +kernel
  simpa only [PrivOK,List.all_eq_true] using a

private def p33_e32Keys0 : List Key := [⟨0,0,false,false⟩,⟨0,0,false,true⟩]
private theorem p33_e32Test0 : p33_e32Keys0.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys2 : List Key := [⟨0,0,true,false⟩,⟨1,0,false,false⟩]
private theorem p33_e32Test2 : p33_e32Keys2.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys4 : List Key := [⟨1,0,false,true⟩,⟨1,0,true,false⟩]
private theorem p33_e32Test4 : p33_e32Keys4.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys6 : List Key := [⟨1,1,false,false⟩,⟨1,1,false,true⟩]
private theorem p33_e32Test6 : p33_e32Keys6.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys8 : List Key := [⟨1,1,true,false⟩,⟨2,0,false,false⟩]
private theorem p33_e32Test8 : p33_e32Keys8.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys10 : List Key := [⟨2,0,false,true⟩,⟨2,0,true,false⟩]
private theorem p33_e32Test10 : p33_e32Keys10.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys12 : List Key := [⟨2,1,false,false⟩,⟨2,1,false,true⟩]
private theorem p33_e32Test12 : p33_e32Keys12.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys14 : List Key := [⟨2,1,true,false⟩,⟨2,2,false,false⟩]
private theorem p33_e32Test14 : p33_e32Keys14.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys16 : List Key := [⟨2,2,false,true⟩,⟨2,2,true,false⟩]
private theorem p33_e32Test16 : p33_e32Keys16.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys18 : List Key := [⟨3,0,false,false⟩,⟨3,0,false,true⟩]
private theorem p33_e32Test18 : p33_e32Keys18.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys20 : List Key := [⟨3,0,true,false⟩,⟨3,1,false,false⟩]
private theorem p33_e32Test20 : p33_e32Keys20.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys22 : List Key := [⟨3,1,false,true⟩,⟨3,1,true,false⟩]
private theorem p33_e32Test22 : p33_e32Keys22.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys24 : List Key := [⟨3,2,false,false⟩,⟨3,2,false,true⟩]
private theorem p33_e32Test24 : p33_e32Keys24.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys26 : List Key := [⟨3,2,true,false⟩,⟨3,3,false,false⟩]
private theorem p33_e32Test26 : p33_e32Keys26.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys28 : List Key := [⟨3,3,false,true⟩,⟨3,3,true,false⟩]
private theorem p33_e32Test28 : p33_e32Keys28.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys30 : List Key := [⟨4,0,false,false⟩,⟨4,0,false,true⟩]
private theorem p33_e32Test30 : p33_e32Keys30.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys32 : List Key := [⟨4,0,true,false⟩,⟨4,1,false,false⟩]
private theorem p33_e32Test32 : p33_e32Keys32.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys34 : List Key := [⟨4,1,false,true⟩,⟨4,1,true,false⟩]
private theorem p33_e32Test34 : p33_e32Keys34.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys36 : List Key := [⟨4,2,false,false⟩,⟨4,2,false,true⟩]
private theorem p33_e32Test36 : p33_e32Keys36.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys38 : List Key := [⟨4,2,true,false⟩,⟨4,3,false,false⟩]
private theorem p33_e32Test38 : p33_e32Keys38.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys40 : List Key := [⟨4,3,false,true⟩,⟨4,3,true,false⟩]
private theorem p33_e32Test40 : p33_e32Keys40.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys42 : List Key := [⟨4,4,false,false⟩,⟨4,4,false,true⟩]
private theorem p33_e32Test42 : p33_e32Keys42.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys44 : List Key := [⟨4,4,true,false⟩,⟨5,0,false,false⟩]
private theorem p33_e32Test44 : p33_e32Keys44.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys46 : List Key := [⟨5,0,false,true⟩,⟨5,1,false,false⟩]
private theorem p33_e32Test46 : p33_e32Keys46.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys48 : List Key := [⟨5,1,false,true⟩,⟨5,2,false,false⟩]
private theorem p33_e32Test48 : p33_e32Keys48.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys50 : List Key := [⟨5,2,false,true⟩,⟨5,3,false,false⟩]
private theorem p33_e32Test50 : p33_e32Keys50.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys52 : List Key := [⟨5,3,false,true⟩,⟨5,3,true,false⟩]
private theorem p33_e32Test52 : p33_e32Keys52.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys54 : List Key := [⟨5,4,false,false⟩,⟨5,4,false,true⟩]
private theorem p33_e32Test54 : p33_e32Keys54.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys56 : List Key := [⟨5,4,true,false⟩,⟨5,5,false,false⟩]
private theorem p33_e32Test56 : p33_e32Keys56.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys58 : List Key := [⟨5,5,false,true⟩,⟨5,5,true,false⟩]
private theorem p33_e32Test58 : p33_e32Keys58.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys60 : List Key := [⟨6,0,false,false⟩,⟨6,0,false,true⟩]
private theorem p33_e32Test60 : p33_e32Keys60.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys62 : List Key := [⟨6,1,false,false⟩,⟨6,1,false,true⟩]
private theorem p33_e32Test62 : p33_e32Keys62.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys64 : List Key := [⟨6,2,false,false⟩,⟨6,2,false,true⟩]
private theorem p33_e32Test64 : p33_e32Keys64.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys66 : List Key := [⟨6,3,false,false⟩,⟨6,3,false,true⟩]
private theorem p33_e32Test66 : p33_e32Keys66.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys68 : List Key := [⟨6,4,false,false⟩,⟨6,4,false,true⟩]
private theorem p33_e32Test68 : p33_e32Keys68.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys70 : List Key := [⟨6,5,false,false⟩,⟨6,5,false,true⟩]
private theorem p33_e32Test70 : p33_e32Keys70.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys72 : List Key := [⟨6,6,false,false⟩,⟨6,6,false,true⟩]
private theorem p33_e32Test72 : p33_e32Keys72.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys74 : List Key := [⟨7,0,false,false⟩,⟨7,0,false,true⟩]
private theorem p33_e32Test74 : p33_e32Keys74.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys76 : List Key := [⟨7,1,false,false⟩,⟨7,1,false,true⟩]
private theorem p33_e32Test76 : p33_e32Keys76.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys78 : List Key := [⟨7,2,false,false⟩,⟨7,2,false,true⟩]
private theorem p33_e32Test78 : p33_e32Keys78.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys80 : List Key := [⟨7,3,false,false⟩,⟨7,3,false,true⟩]
private theorem p33_e32Test80 : p33_e32Keys80.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys82 : List Key := [⟨7,4,false,false⟩,⟨7,4,false,true⟩]
private theorem p33_e32Test82 : p33_e32Keys82.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys84 : List Key := [⟨7,5,false,false⟩,⟨7,5,false,true⟩]
private theorem p33_e32Test84 : p33_e32Keys84.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys86 : List Key := [⟨7,6,false,false⟩,⟨7,6,false,true⟩]
private theorem p33_e32Test86 : p33_e32Keys86.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys88 : List Key := [⟨7,7,false,false⟩,⟨7,7,false,true⟩]
private theorem p33_e32Test88 : p33_e32Keys88.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys90 : List Key := [⟨8,1,false,false⟩,⟨8,1,false,true⟩]
private theorem p33_e32Test90 : p33_e32Keys90.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys92 : List Key := [⟨8,2,false,false⟩,⟨8,2,false,true⟩]
private theorem p33_e32Test92 : p33_e32Keys92.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys94 : List Key := [⟨8,3,false,false⟩,⟨8,3,false,true⟩]
private theorem p33_e32Test94 : p33_e32Keys94.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys96 : List Key := [⟨8,4,false,false⟩,⟨8,4,false,true⟩]
private theorem p33_e32Test96 : p33_e32Keys96.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys98 : List Key := [⟨8,5,false,false⟩,⟨8,5,false,true⟩]
private theorem p33_e32Test98 : p33_e32Keys98.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys100 : List Key := [⟨8,6,false,false⟩,⟨8,6,false,true⟩]
private theorem p33_e32Test100 : p33_e32Keys100.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys102 : List Key := [⟨8,7,false,false⟩,⟨8,7,false,true⟩]
private theorem p33_e32Test102 : p33_e32Keys102.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys104 : List Key := [⟨8,8,false,false⟩,⟨8,8,false,true⟩]
private theorem p33_e32Test104 : p33_e32Keys104.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys106 : List Key := [⟨9,2,false,false⟩,⟨9,2,false,true⟩]
private theorem p33_e32Test106 : p33_e32Keys106.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys108 : List Key := [⟨9,3,false,false⟩,⟨9,3,false,true⟩]
private theorem p33_e32Test108 : p33_e32Keys108.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys110 : List Key := [⟨9,4,false,false⟩,⟨9,4,false,true⟩]
private theorem p33_e32Test110 : p33_e32Keys110.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys112 : List Key := [⟨9,5,false,false⟩,⟨9,5,false,true⟩]
private theorem p33_e32Test112 : p33_e32Keys112.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys114 : List Key := [⟨9,6,false,false⟩,⟨9,6,false,true⟩]
private theorem p33_e32Test114 : p33_e32Keys114.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys116 : List Key := [⟨9,7,false,false⟩,⟨9,7,false,true⟩]
private theorem p33_e32Test116 : p33_e32Keys116.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys118 : List Key := [⟨9,8,false,false⟩,⟨9,8,false,true⟩]
private theorem p33_e32Test118 : p33_e32Keys118.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys120 : List Key := [⟨9,9,false,false⟩,⟨9,9,false,true⟩]
private theorem p33_e32Test120 : p33_e32Keys120.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys122 : List Key := [⟨10,3,false,true⟩,⟨10,4,false,false⟩]
private theorem p33_e32Test122 : p33_e32Keys122.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys124 : List Key := [⟨10,4,false,true⟩,⟨10,5,false,false⟩]
private theorem p33_e32Test124 : p33_e32Keys124.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys126 : List Key := [⟨10,5,false,true⟩,⟨10,6,false,false⟩]
private theorem p33_e32Test126 : p33_e32Keys126.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys128 : List Key := [⟨10,6,false,true⟩,⟨10,7,false,false⟩]
private theorem p33_e32Test128 : p33_e32Keys128.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys130 : List Key := [⟨10,7,false,true⟩,⟨10,8,false,false⟩]
private theorem p33_e32Test130 : p33_e32Keys130.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys132 : List Key := [⟨10,8,false,true⟩,⟨10,9,false,false⟩]
private theorem p33_e32Test132 : p33_e32Keys132.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys134 : List Key := [⟨10,9,false,true⟩,⟨10,10,false,false⟩]
private theorem p33_e32Test134 : p33_e32Keys134.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys136 : List Key := [⟨10,10,false,true⟩,⟨11,5,false,true⟩]
private theorem p33_e32Test136 : p33_e32Keys136.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys138 : List Key := [⟨11,6,false,false⟩,⟨11,6,false,true⟩]
private theorem p33_e32Test138 : p33_e32Keys138.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys140 : List Key := [⟨11,7,false,false⟩,⟨11,7,false,true⟩]
private theorem p33_e32Test140 : p33_e32Keys140.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys142 : List Key := [⟨11,8,false,false⟩,⟨11,8,false,true⟩]
private theorem p33_e32Test142 : p33_e32Keys142.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys144 : List Key := [⟨11,9,false,false⟩,⟨11,9,false,true⟩]
private theorem p33_e32Test144 : p33_e32Keys144.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys146 : List Key := [⟨11,10,false,false⟩,⟨11,10,false,true⟩]
private theorem p33_e32Test146 : p33_e32Keys146.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys148 : List Key := [⟨11,11,false,false⟩,⟨11,11,false,true⟩]
private theorem p33_e32Test148 : p33_e32Keys148.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys150 : List Key := [⟨12,7,false,true⟩,⟨12,8,false,true⟩]
private theorem p33_e32Test150 : p33_e32Keys150.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys152 : List Key := [⟨12,9,false,true⟩,⟨12,10,false,true⟩]
private theorem p33_e32Test152 : p33_e32Keys152.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys154 : List Key := [⟨12,11,false,true⟩,⟨12,12,false,true⟩]
private theorem p33_e32Test154 : p33_e32Keys154.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys156 : List Key := [⟨13,8,false,true⟩,⟨13,9,false,true⟩]
private theorem p33_e32Test156 : p33_e32Keys156.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys158 : List Key := [⟨13,10,false,true⟩,⟨13,11,false,true⟩]
private theorem p33_e32Test158 : p33_e32Keys158.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel
private def p33_e32Keys160 : List Key := [⟨13,12,false,true⟩,⟨13,13,false,true⟩]
private theorem p33_e32Test160 : p33_e32Keys160.all (acrossTest p33_e32 p33_e32Root) = true := by decide +kernel

theorem p33_e32_checked : AcrossChecked p33_e32 p33_e32Root := by
  apply across_of_test
  rw [show groups = p33_e32Keys0 ++ p33_e32Keys2 ++ p33_e32Keys4 ++ p33_e32Keys6 ++ p33_e32Keys8 ++ p33_e32Keys10 ++ p33_e32Keys12 ++ p33_e32Keys14 ++ p33_e32Keys16 ++ p33_e32Keys18 ++ p33_e32Keys20 ++ p33_e32Keys22 ++ p33_e32Keys24 ++ p33_e32Keys26 ++ p33_e32Keys28 ++ p33_e32Keys30 ++ p33_e32Keys32 ++ p33_e32Keys34 ++ p33_e32Keys36 ++ p33_e32Keys38 ++ p33_e32Keys40 ++ p33_e32Keys42 ++ p33_e32Keys44 ++ p33_e32Keys46 ++ p33_e32Keys48 ++ p33_e32Keys50 ++ p33_e32Keys52 ++ p33_e32Keys54 ++ p33_e32Keys56 ++ p33_e32Keys58 ++ p33_e32Keys60 ++ p33_e32Keys62 ++ p33_e32Keys64 ++ p33_e32Keys66 ++ p33_e32Keys68 ++ p33_e32Keys70 ++ p33_e32Keys72 ++ p33_e32Keys74 ++ p33_e32Keys76 ++ p33_e32Keys78 ++ p33_e32Keys80 ++ p33_e32Keys82 ++ p33_e32Keys84 ++ p33_e32Keys86 ++ p33_e32Keys88 ++ p33_e32Keys90 ++ p33_e32Keys92 ++ p33_e32Keys94 ++ p33_e32Keys96 ++ p33_e32Keys98 ++ p33_e32Keys100 ++ p33_e32Keys102 ++ p33_e32Keys104 ++ p33_e32Keys106 ++ p33_e32Keys108 ++ p33_e32Keys110 ++ p33_e32Keys112 ++ p33_e32Keys114 ++ p33_e32Keys116 ++ p33_e32Keys118 ++ p33_e32Keys120 ++ p33_e32Keys122 ++ p33_e32Keys124 ++ p33_e32Keys126 ++ p33_e32Keys128 ++ p33_e32Keys130 ++ p33_e32Keys132 ++ p33_e32Keys134 ++ p33_e32Keys136 ++ p33_e32Keys138 ++ p33_e32Keys140 ++ p33_e32Keys142 ++ p33_e32Keys144 ++ p33_e32Keys146 ++ p33_e32Keys148 ++ p33_e32Keys150 ++ p33_e32Keys152 ++ p33_e32Keys154 ++ p33_e32Keys156 ++ p33_e32Keys158 ++ p33_e32Keys160 by decide +kernel]
  simp only [List.all_append, Bool.and_true, p33_e32Test0, p33_e32Test2, p33_e32Test4, p33_e32Test6, p33_e32Test8, p33_e32Test10, p33_e32Test12, p33_e32Test14, p33_e32Test16, p33_e32Test18, p33_e32Test20, p33_e32Test22, p33_e32Test24, p33_e32Test26, p33_e32Test28, p33_e32Test30, p33_e32Test32, p33_e32Test34, p33_e32Test36, p33_e32Test38, p33_e32Test40, p33_e32Test42, p33_e32Test44, p33_e32Test46, p33_e32Test48, p33_e32Test50, p33_e32Test52, p33_e32Test54, p33_e32Test56, p33_e32Test58, p33_e32Test60, p33_e32Test62, p33_e32Test64, p33_e32Test66, p33_e32Test68, p33_e32Test70, p33_e32Test72, p33_e32Test74, p33_e32Test76, p33_e32Test78, p33_e32Test80, p33_e32Test82, p33_e32Test84, p33_e32Test86, p33_e32Test88, p33_e32Test90, p33_e32Test92, p33_e32Test94, p33_e32Test96, p33_e32Test98, p33_e32Test100, p33_e32Test102, p33_e32Test104, p33_e32Test106, p33_e32Test108, p33_e32Test110, p33_e32Test112, p33_e32Test114, p33_e32Test116, p33_e32Test118, p33_e32Test120, p33_e32Test122, p33_e32Test124, p33_e32Test126, p33_e32Test128, p33_e32Test130, p33_e32Test132, p33_e32Test134, p33_e32Test136, p33_e32Test138, p33_e32Test140, p33_e32Test142, p33_e32Test144, p33_e32Test146, p33_e32Test148, p33_e32Test150, p33_e32Test152, p33_e32Test154, p33_e32Test156, p33_e32Test158, p33_e32Test160]

end Erdos151.Order67.Master
